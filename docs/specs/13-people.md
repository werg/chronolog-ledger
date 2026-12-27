# People, their devices, and the transaction they sign

Status: design for review, 23 December 2026. **Built in another place than this says:** accounts of several devices and people, with weights, helpers, a waiting time for changes and limited rights, are the contract `account` (`crates/contracts/account`, [CORE.md](../CORE.md)), and the kernel knows only keys and things. So its tables of persons and devices (§3 to §5) will not come into the kernel. **Built in the kernel:** `once`, `rules` in an intent, and who pays for an entry ([20-FOUNDATION-COMPLETENESS.md](20-FOUNDATION-COMPLETENESS.md) §2.5, in place of §8 here). **Not built:** freezing (§12), hidden payments and names that nobody can connect (§10).

**Written before value lay in rows and contracts became programs** (2026-12-24, [03](03-RESOURCES-AND-AUTHORITY.md), [04](04-PROGRAMS.md)). What it says about persons and devices holds. Where it speaks of the old forms, read:

| Here | Now |
|---|---|
| an object that somebody owns | a balance, a row that was laid, or a note in an `account` |
| an object under a contract, its account (`objectPrincipal`) | a thing. Its id is its account |
| inputs, outputs, withdrawals, references, redeemers | rows, takes and asks |
| a capability, a permission with `SpendCap` | a right that an `account` gives, or a row with terms |
| `requiredSigners` | `signers` |
| what a person's consumed objects held (§5), the holder of an object (§12.3) | the owner of each row a take is from. A row says whose it is, so nothing has to be looked up |
| a new term or target of the contracts' language (`canBeFrozen`, `Freeze`) | a field of the question |
| `closeMs`, `finalMs`, `includeMs`, `posts.ts` | `waitMs` of a vault, and the terms of a `watch` ([06 §3](06-COMPOSITION-AND-MINIMAL-CORE.md), [07](07-DISPUTES.md)) |

It rests on Spec 03 (what is owned, and the kernel), Spec 07 (vaults), Spec 12 (changing the program), and on two pages whose rules it does not repeat:

- [14-TOPICS.md](14-TOPICS.md): where everything lies in the state, the form of the plain payment, the chain of a device's entries, free transactions;
- [15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md): what keeps things from happening twice.

It replaces what was a `person` or an `office` contract, and is now an `account` with several members (Spec 04 §7). Section 16 lists what changes in the other pages.

## 1. The idea

- **A person is an id, and the ledger knows which devices speak for it.** The id is the hash of their first key and stays the same for good. Money, objects and permissions belong to the id, never to a device.
- **Only the person's own keys change their devices**: the passkey, the recovery code or the helpers in its place, and more than half of the devices. Whoever runs the log has no say in it.
- **A transaction names persons, and each signature names a device.** So the same request from the phone and from the laptop is the same request.
- **One signature is enough for an ordinary payment.** Nobody signs a fact around it. The everyday payment has a form of its own in fixed bytes, which a machine can check and prove quickly (§6.6).
- **Whoever wants work done can be made to pay for it**, also when the work ends in a refusal.

**Words.** A *standing device* has a word in who speaks for the person. A *card device* only pays or acts, and hangs on the standing device that added it. A *step* makes the next list of keys. The *sender* is the person whose device enters the transaction in the log: it adds its number and the date and signs the whole. The *payer* pays the fee, and is the sender unless the body names somebody else (§8.4). *Now* is the time that counts for the entry: its own date where members close windows ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)), and the time of the batch in an agreed order.

`H(tag, a, b …)` is SHA-256 over the UTF-8 bytes of the tag and then the parts, as they are. CBOR is the ledger's strict CBOR. An id has 32 bytes. An amount has 32 bytes with the highest first. Numbers in the fixed records of §2 and §6.6 stand with the lowest byte first, as in the tree. All lists that are called sorted are sorted by bytes or by number, and nothing is in them twice.

**Somebody has to close.** Everything here about removed devices and waiting times holds for what is final, and something is final only when nothing earlier can come any more. Two ways give that: closings by the members present, and an agreed order. For the second, **one key is enough**: an owner's device, Namlu or another service, or a committee.

- *With closings* everybody dates their own entries. A device can date one back to the last closing, and no further. Where money is held that is at most a minute ago, since time closes there by the calendar (`settles: 'topics'`, Spec 10). On a page where nobody writes it can be long ago.
- *In an agreed order* a single orderer who lies can leave entries out and date batches as they like, within what Spec 12 §4 says. So they could shorten a waiting time or open a new day early. They can never sign for a person, change a person's devices or move money.
- *Where nobody closes anything*, a removed key can date an entry before its removal for ever. The runtime refuses a price there (`PRICE_NEEDS_CLOSING`). Without a price it warns whoever binds such a ledger (`LEDGER_WITHOUT_CLOSING`), and says it to everybody who opens it.

## 2. What the state holds

Everything of one person lies in their topic, `account/<id>` (Spec 14 §2). A contract has a topic of the same kind, without the rows for a person and devices.

| Row | Its place in the topic | Row, greatest size | Who can change it |
|---|---|---:|---|
| The person | one | CBOR, 2,913 | the person's keys, by the acts of §4 |
| A device | the id of its main key | record, 64 | the device by what it enters, the person by changing it |
| A balance | the asset's id | 17 | anyone can pay in |

What else lies there (the marks of `once`, what was used of the free transactions) is in Spec 14 §2 and §3 and Spec 15 §2.

### 2.1 The person

```text
{ step:      { number: u32, hash: Id },                the last step (§4.2)
  devices:   [ { by: null | Id, id: Id } ],            1 to 16, sorted by id: that of the main key. `by`: null for a standing
                                                       device, else the standing device that a card device hangs on
  proofs:    [ { id: Id, kind: "passkey" | "code" } ], 0 to 4, sorted
  helpers:   [ { who: Id, weight: 1..65535 } ],        0 to 16, sorted by who, never the person
  threshold: u32,                                      0 if there are no helpers, else 1 to the sum of the weights
  waitMs:    0..34,560,000,000,                        at most 400 days, 7 days unless the person says otherwise
  asks:      { passkey, code, half },                  for each null, or { madeMs, waits: null | { step: Id, sinceMs } } (§4.3)
  former:    [ { list: Id, untilMs, by: 1..3 } ],      0 to 4 lists that can still be gone back to, and what made the step after (§4.5)
  paid:      bool,                                     whether the next step is paid for already (§4.7)
  seat:      null | Id,                                 the commitment to the person's current secret (§10)
  daily:     null | Id,                                 the hidden limits for a day (§10.1), changed only by a step
  lasting:   null | Id }                               that to their lasting one, written once and never again
```

- **No row** means: this person has one device, the first key, with all rights and no limit, and no proofs. That holds for every id, so nobody has to register.
- **At least one standing device, always.** So more than half of the devices is a key that every person has.
- In the largest case the row has 2,913 bytes (calculated).

### 2.2 The devices

A device has a **card**, which seldom changes, and a **row**, which changes with every entry of the device that counts. The state holds the row. The card travels with each signature.

| Bytes of the card, 192 | What they hold |
|---|---|
| 0–31 | the person's id |
| 32–47, 48–63 | the daily key: `p`, then the root of its key tree (Spec 08). All 32 are zero if there is none |
| 64–95 | the principal id of the device's ML-DSA-65 key, its **main key** |
| 96–127, 128–159 | the assets of the two limits, sorted. 32 zeros where there is none |
| 160–171, 172–183 | their amounts for a day, in the same order |
| 184–187 | the running number it starts at |
| 188 | the rights: the sum of 1 pay, 2 grant, 4 act; 16 if the device has limits; 32 if the limits speak only of the assets they name (§5) |
| 189–191 | zeros |

| Bytes of the row, 64 | What they hold |
|---|---|
| 0–31 | the hash of the card that counts now |
| 32–35 | the last running number that counted |
| 36–39 | the day that the two amounts belong to, and in the highest bit whether the device is switched off (§4.4) |
| 40–51, 52–63 | spent on that day of the card's first and second asset |

- **The card's hash** is BLAKE3 `keyed_hash` of its 192 bytes, under the hash of the text `chronolog-ledger/device/v1`.
- **Two rows are different:**
  - *The first key's.* It has no card, so the person's id stands in place of the card's hash. It has all rights, no limits, and starts at 0. The first entry of that key that counts makes the row.
  - *A removed device's.* It is a mark that stays for good: 32 zeros, then the number 2^31 − 1, then zeros. No number can come after that one.
- **A person's id is never taken for a card's hash**, though the two can stand in the same place. They are made by different functions from different texts (§3). That no two such hashes agree is one of the named assumptions of §15.
- **Limits:** without the 16 there is no limit, and the bytes for limits are zero. With it, the card names 0 to 2 assets. So no limit at all can't be mistaken for a limit of nothing. This page writes `limits: []` for a device with the 16 that names no asset: it spends nothing.
- **The form of a card is checked without the state** (`person:malformed`): the zeros, no unknown right, a daily key only with `pay`, the 32 only with the 16. An asset that the limits do not name can't be spent by this device at all, unless the card has the 32. Then it is spent without a limit.
- **A person can add a main key only once.** Where there is a row of any kind, adding is refused (`person:key_used`). Otherwise the numbers would begin again, and what the key signed long ago would count a second time. The one exception is the first key, when the first change gives it a card (§3).
- The person's own devices keep each other's cards (§10). A lost card of a removed device is no loss, since removing needs only the id of its main key.

### 2.3 Balances

A balance is a byte string of 16 bytes, the lowest first, and with its CBOR head `0x50` 17 bytes in the state tree.

- **Always 16 bytes, zeros included.** Any other length is refused, or one amount would have two forms.
- *A plain value of up to 64 bytes is one hash step,* like the tree's fixed record of 64 bytes, and a witness shows about 22 bytes for it in place of 65 (from the format, not measured).
- *A hidden proof of "at least so much"* can read it: the 17 bytes, taken as one number, are 256 × balance + 80. That is why the lowest byte comes first. Computed from the present circuit, not built.
- **The row goes when the balance is zero.** Whether somebody is frozen does not stand here (§12.2).
- Nobody opens an account, and no payment asks whether the payee has one (Spec 14 §3).

### 2.4 The rights

| Right | Needed by a signer who |
|---|---|
| `pay` | withdraws from their account; consumes an object of their own that holds resources and nothing else (no data, no capability); uses a permission they hold to spend or withdraw; pays a fee above 0 |
| `grant` | makes a capability in their name, revokes one, or hands on an object that carries one; defines, mints or burns as an issuer |
| `act` | consumes an object of their own that has data, such as a deed or a membership; signs a transaction in which any contract runs; signs a statement; uses a permission to act; publishes a program; or signs without any of the other needs |

- **Why `act` wherever a contract runs:** a contract sees that a person signed and not what for. A phone that may only pay could otherwise add its signature to a payment and release somebody's deposit with it.
- **Why data needs `act`:** a limit counts resources only, so a deed would cost a stolen phone nothing to give away.
- **What somebody lays or gives counts toward the limit** as if it were paid, and a standing order holds its amount out of the limit as long as it stands (§5). So a device with limits may have `grant`.
- *Who may change the list of keys is no right in a card.* It goes by §4 alone, and there every standing device is alike.
- A signer needs each right that applies. A missing one is `person:not_allowed`.
- A contract sees persons (`tx.signers`). It never sees devices, and a person counts once.
- **The daily key can only `pay`, and only signs what its own device enters.** Its numbers are counted there and nowhere else (§4.6). If any other right is needed, or somebody else enters the transaction, the main key signs. So everything that gives or takes power has an ML-DSA-65 signature.

## 3. The first key

`personId = principalId(firstKey)` (Spec 00 §2).

A signature can say that it is the first key's (`kind: "first"`, §6.2). It counts only if **both** hold: the key's hash is the person's id, and the person's topic has under this id either no device row, or one with the person's id in place of a card's hash.

**How a removed first key stays powerless:**

1. The first step of a person writes their row (§4.2). In it the first key either gets a card like any other device, and goes on counting its numbers, or its row becomes the mark of a removed device. Either way `kind: "first"` is refused from then on (`person:not_a_device`).
2. **No rule takes away a person's row, a device's row or a mark.** Persons and devices have no delete: their writes are "put", in all implementations. A person's row always has a device (§2.1), so there is no empty person to clean up.
3. "There is no row" has to be shown. A row that a witness or a device lacks is `missing`, which is never an outcome (Spec 05 §6). Nobody can pass a hidden row off as none.
4. Taking over the state under a new program checks and proves that it keeps all these rows, marks included (Spec 12 §5).
5. A person's row is made in one way only: by the first key, while there is none. A contract has no key, so it can never have one.

**Another ledger is another person.** There somebody has no row, so a first key used twice would still speak for them. A device therefore makes a fresh first key for each ledger, **and fresh proof keys too:** it seals their private halves to the passkey's and the code's own keyring in the account, and deletes them. So nobody types anything in, and the ledgers don't show that it is one person. *For a name that nobody shall connect with the person* they lie in the names' own box instead, which helpers can't bring back (§10.2). A bad device gains nothing by that, since it names the proofs of a new ledger anyway. If somebody uses one key in several, the client writes their row in each, and removes a lost device in each. It says so where a person looks at their devices. This matters most for vaults: a vault that closes pays at home to the id that had the money away. So whoever holds something away has their row written at home too, before the first deposit.

## 4. Changing a person

### 4.1 The rule

It is Chronolog's rule for every list of keys, for an account as for a ledger (`docs/SIGNER_REMOVAL.md` and `packages/authority/src/signers.ts` there, not released yet), and what is said of it here is for reading. A ledger gives it three things of its own: **keys made for this ledger alone, the ledger's dates to count the days by, and helpers who are persons of this ledger.**

> A person has devices, a passkey and a recovery code. Three keys count: **the passkey, the code (or helpers who reach the threshold), and more than half of the standing devices.** Two of them make a step at once. One alone waits until the wait is over, counted from the entry with which that key first stood behind the step. A device together with any of the three keys stops what waits. A step gives the whole new list.

- *The helpers count as the code and not beside it.* As a key of their own they would give whoever has the paper and the helpers two keys. (Searched in 5,256 cases of owner against thief: better for the owner in 418 and worse in 461.) Each signs for themselves, with a standing device of their own. So everybody sees who helped, nobody holds the code afterwards, and one who was replaced counts no more.
- *No administrator, issuer or voter of the log can make, stop or hurry a step.* There is no act for it. The account of the person appears nowhere.
- *The passkey and the code sign nothing else.* They pay nothing and agree to nothing.

### 4.2 The acts

They have a form of their own beside the payment and the general transaction, and nothing else happens in such an entry. So no payment can hide behind a change.

```text
Act = { log, domain, person, act, atMs, yes: [ yes ], pays: null | sender }

act = { kind: "step", step }                          the next list
    | { kind: "ask",  step, madeMs }                  one key begins to wait
    | { kind: "stop", step: Id }                      ends what waits for this step
    | { kind: "off",  device: Id, after: Id }         switches a device off (§4.4)
    | { kind: "card", add: [ card ], remove: [ Id ], own: null | card }       card devices (§4.4)
    | { kind: "renew", card }                         a new card for the sender's own device (§4.6)
    | { kind: "seat", commitment, lasting: null | Id }   the current secret (§10); the lasting one the first time only

step = { after: Id, devices: [ card | Id ], proofs, helpers, threshold, waitMs, daily }
yes  = { person: Id, key: bytes[1952], signature: bytes[3309] }       sorted by the key's id
```

- **A yes signs the act and not the entry:** `H("chronolog-ledger/act/v1", log, domain, person, CBOR(act))`. So everybody signs wherever they are and in any order, nobody has to know who else will, and somebody gathers the yeses and enters them together. Whoever takes one out leaves an act with fewer keys, and it is judged as that.
- **`after` is the hash of the step it goes on from.** So a step counts at most once, and one that was made for an older list is refused (`person:other_step`). What a step's hash covers is Chronolog's, with test vectors for Rust and Lean.
- **`pays`** is the sender as in §6.3, and signs the whole entry. Anybody can be it: a device of the person, a friend, a service. For what is free (§4.7) it may be `null`. Then nobody has to have a device or money.
- A `card` that adds, `renew` and `seat` are the sender's own acts. They have no yes, `pays` is a device of the person, and its running number keeps them from coming twice.
- **All acts come before every payment,** those by two keys first, and where members vote they are dated a few seconds ahead ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3). So whoever has a stolen phone can't hold them up with small entries.

**Carrying out a step.** `devices` names every standing device of the new list: by its id if it stood before, by its card if it is new. Devices that aren't named get the mark of a removed one, and the card devices that hang on them too. A new one gets a row with its card's hash. More than 16 devices in all is `person:too_many`. **All that waited is over**, and whoever still wants it asks anew. A device that was switched off is on again if the step names it.

**The first step,** while there is no row, is signed by the first key alone and counts at once, whatever it says. It is the only device, so there is nobody to ask.

### 4.3 Asking with one key

1. `ask` puts the step's hash and the time of the entry into `asks`, under the key that stands behind it. The step has to be possible at this moment.
2. **One waits for each of the three keys,** side by side. A second one under the same key is refused while the first waits (`person:waits_already`), or a thief could begin the wait anew for ever. A yes can't be taken back with the same key either: whoever has a copy of the passkey could then cancel the owner's ask.
   - **An ask behind which stand a device and one of the three keys ends all others.** Those are the ones who could stop them anyway. In two acts, the thief's next ask would get in between.
3. **`madeMs` has to be later than that of the last ask under this key, and not later than the entry's own date.** The last one stays in the row after a stop, and goes with the next step. Without the first, anybody could enter a stopped ask again. Without the second, a thief asks once with a date in a thousand years, and the owner can never ask with that key again.
4. When `waitMs` is over, **anybody enters the `step`, without any yes.** So a recovery doesn't depend on the lost device. If the step is no longer possible, it is refused, and only one that goes through takes a place in the person's topic.
5. `stop` needs one standing device and one of the three keys. For a person with one device that is the device alone.

**A client shows what waits on every device of the person, unasked**, with who gains and who loses, and offers to stop it there. The wait protects only somebody who hears of it. With windows an ask can be dated back by as much as the window is open, so the wait can be that much shorter (§1).

### 4.4 At once, with one device

**Switching off.** Any standing device switches off any other device. That one can then give nothing away: it can't pay, lay, grant or act for a contract. Its card devices are off with it, and `seat` is emptied, so it can't pay hidden either (§10).

- **A device that is off can still switch off others,** and keeps its word in steps. So switching goes only one way, and its order doesn't matter: whoever begins, the owner can stop a thief's phone with any device they have left. At worst everything is off until a step comes, and no money leaves.
- **Only a step switches on again.** `after` names the step it was made after, so an old one can't be entered again later.
- *The price* (a search over 408 cases with a stolen device): the thief gets less in 120 and never more. In 104 an owner who still has a device can't pay for longer.

**Card devices,** such as an agent, a till or a child's phone, stand in the list and have no word in it. A standing device that isn't off adds and removes them at once.

- *A card is within the rights of the device that adds it, and its limits come out of that device's own:* `own` is that device's new card, lower by as much. **It can give away only what it has not spent today:** after it, its own limit is not below that. Otherwise an unlocked phone alone spends its limit, hands the same limit to a card that begins at 0, takes it back and does it again, without end (found by a1d003's search). When that device takes the card away again, the limits go back the same way, with what was spent of them today. So nobody gets more to spend by adding devices.
- *It counts only once it has been entered,* and never by a signature alone. So nobody has to remove one that the ledger doesn't know.
- *Any standing device may remove any card device.*

### 4.5 When a thief has two keys

A thief with the unlocked phone and the passkey makes a step at once. Two things stand against that.

**A step can't raise what may be spent in a day.** For each asset, the limits of all devices after it, with what standing orders hold out of them (§5), add up to no more than before. Only two ways lead higher: **both proofs, at once,** or the wait. *Without this* a thief with two keys empties the account in the first minute, and going back is of no use.

> **As long as a step can still be gone back over, no limit rises and no wait gets shorter, whoever asks for it.**

Otherwise the thief's first step names a new passkey and a new code, both their own. With these "both proofs" the second step raises the limits at once, a minute later. (Found by a1d003 on 2026-12-23: in the search the owner lost 100 instead of 1.)

- No limit counts as endless, also for the assets that a card with the 32 doesn't name.
- **A device that comes in by a step has used up its limit for today,** unless both proofs stand behind the step, or an ask that waited, and no former place is taken. Whoever goes back over a step with other keys begins with the limit used up as well: otherwise a thief's phone spends it, goes back with two keys and spends it again (5 of 3 in the search). So nothing passes on from those who go, and no order matters. Otherwise what a removed device had spent would be forgotten, and whoever goes back over the step could spend it again (4 of 3 in the search). *The price:* whoever replaces a phone with only one of the two proofs pays from it from midnight UTC on. With passkey and code it pays at once.
- The old cards come with the entry, since the state holds only their hashes. One that isn't there counts as nothing. The person's devices keep them (§10).

**Whoever has more keys than made it goes back over it,** as long as it is younger than the wait of the list before. Passkey and code together count for more than any other two. So two keys go over a step that one made after its wait, and both proofs go over one that a thief made with the phone and the passkey. Otherwise the first of two steps after the same list counts, in the ledger's order.

- *Why not both proofs alone:* the owner has the laptop and the passkey, the thief the paper code. The owner misses the week, and the thief's step goes through. This way the owner gets it back in the second week.
- For that `former` keeps the hash of each list that such a step replaced, and `by` what made the step. The entry brings that list, and its keys are the ones that count, helpers and threshold included. So a helper who was replaced since counts for that time, or a thief would replace them first. `after` names the step that had made it. All steps since are void.
- Going back may raise limits too, if no older place is taken. With other keys than both proofs that holds from the next day on (§4.5, above).
- **Payments made meanwhile stay.** Devices that were removed come back with fresh keys, since a mark is for good.
- **There are four places. When all are taken, a further step by weaker keys is refused** until one runs out (`person:full`). If the oldest gave way, a thief could push the owner's list out with a few steps. A step by both proofs takes no place. *Searched* (a1d003, 58,962 cases in which the owner can go back, with 1, 2 and 4 places): in none is a place missing for going back, and the number makes no difference for safety. It is one parameter in Chronolog's rule, the same for accounts and ledgers.
- *The price:* somebody without the code can make four steps in one wait and no more. And a thief with two keys can hold up raises until the owner goes back, or for one wait if the owner does nothing. They can delay and take nothing.

### 4.6 The running number, and renewing a device

**Each device has one running number over all its cards** (Spec 14 §3). An entry carries it, and counts only if it is above the one in the row and at most 1,024 above. The row then holds the entry's number. Here is what that means for keys and cards:

- **What is signed always names the account**, through the card's hash, since the card begins with the person's id. The first key signs with the person's id itself. So if two people add the same main key, nothing signed for one of them counts for the other.
- **The daily key's number** (Spec 08) is the entry's number minus the start in the card, 0 to 1,023. So each of them belongs to one entry that counts, and a device that keeps its place in the chain signs once with it. An entry signed with the main key takes a number too, and may be beyond the 1,024 of the card. Otherwise a card that is used up could never be renewed.
- Numbers may have gaps. The highest that can be used is 2^31 − 2: the top bit of the 4 bytes has another use in the plain payment, and 2^31 − 1 marks a removed device. With steps of at most 1,024, using them all up takes over two million entries that count.
- An entry refused for its number (`person:number`) is free and changes nothing.
- When several people sign, only the sender's device has its number moved. For the others `once` stops a repeat (§6.2).

**`renew` replaces a device's own card in its row**: a new daily key once the old one's numbers run low, or lower limits.

- Main key, person and rights stay. Limits may only fall: each new one names an asset that the old card named, with no higher amount. A device that had none may get any. It may give up the 32 and not take it.
- **The daily key is always a new one**, or none. A renewal that keeps the old one is refused, or its numbers would be used a second time. After more than 8 signatures with one number others could begin to forge.
- **The new start is above the last number that counted, this renewal's own included, and at most 1,024 above it.** So whatever the old card signed is dead, and an old renewal can never come back.
- **The day stays, and what was spent goes along by asset**, since the new card may have an asset in the other place. What was spent of an asset the card no longer names is dropped, and that asset can't come back. So nobody gets a second day's limit by renewing.
- A client makes each daily key for one device in one ledger, and never goes back to an earlier one. It renews once it is 768 numbers above the start or above the row, whichever comes first. The second happens when many entries in a row were refused for free.

**Dated ahead by mistake.** The next entry names the one *before* the wrong one and takes a higher number (Spec 14 §4.1). That works for any entry, also the first one of a card or a wrong renewal.

### 4.7 What is free, and what is paid ahead

**A thief who empties the account must not keep the owner from locking them out.** So these are always free, accepted or refused, and are never refused for lack of money: *a step that only takes devices away, switching off, stopping, removing card devices, and carrying out what has waited.*

- **Each of them uses up something that was paid for:** a device that somebody paid to add, or an ask. One that changes nothing is refused (`person:nothing_to_do`). So nobody can fill a ledger with them.
- They stand outside the running numbers and leave no mark for `once`. When the ledger gets another orderer ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4), a later entry of the same device could otherwise get in first and kill the removal.
- **One step that also adds something is paid ahead.** Whoever pays for a step pays for the next one with it, unless one is paid already (`paid`). So somebody who has lost all devices and all money still gets back in, once. After that anybody can pay for them.
- *What the door does,* since free entries could be sent without end: §8.4.

### 4.8 What a thief can do

| The thief has | They can | They cannot | What ends it |
|---|---|---|---|
| A card device | spend its limit each day | anything about the list | Any standing device removes it, at once |
| One standing device of several | spend its limit each day; switch the others off; remove card devices | raise a limit, make or ask for a step alone, stop one alone | Any other device switches it off, at once. Two keys take it off the list |
| The only device | the same; ask for a step, and stop one | hurry it | Passkey and code, at once. One of them, after the wait, if the thief doesn't stop it |
| A device and the passkey, two keys if it is the only one | make a step at once, and throw the owner's devices out | spend more in a day than all devices could before | Passkey and code go back over it, within the wait |
| The passkey or the code alone | ask, and wait | anything at once; stop anything | A device with any key stops it |
| Passkey and code | everything | | Nothing. **So the code lies somewhere else than the phone** |
| Helpers short of the threshold | nothing | | A step replaces them |

So a client asks each person for a passkey, a code on paper, and a limit on each device. It says so if somebody has only one of the three.

**A step can be taken back for a while** if whoever orders the ledger is replaced and the last batches are given up (Spec 09 §4). It is entered again before anything new, and the person's device says if it is missing.

## 5. The daily limit

A limit is an amount of one asset for one day and one device. The rules keep it. It holds for whatever this device signs, also when somebody else enters the transaction. So the limits of all who sign count.

**What counts.** For each asset, for a signer whose device has limits:

```text
own     =  what the signers' takes and rows laid before take from what is the person's
others  =  everything else that is taken in this transaction in this asset
back    =  what lands in the person's balance

out     =  own − max(0, back − others),    and never below 0
```

- **What comes back is first taken to be the others' money.** Otherwise a stolen phone could have somebody else's 100 paid to its owner in the same transaction as 100 of the owner's go to the thief, and count 0. Example: the person puts in 10 and gets 4 in change, and nobody else puts anything in. Then `out` is 6. If somebody else puts in 4, `out` is 10.
- Then the fee is added, if the person pays it: nothing that comes back makes up for it. Of units that are not interchangeable, each counts 1.
- What was spent today plus `out` may not be over the limit (`person:over_limit`). An asset with `out > 0` that the card does not name is refused with the same code.
- **Each asset has a limit of its own.** Nothing is converted, because the ledger knows no exchange rates. A card names two assets. What holds for all others is one bit of it: nothing at all, or no limit. *For a standing device the client takes "no limit" and says so,* or a person with five assets could send only two of them. For a card device it takes "nothing".
- **What is laid or given counts as spent:** a row with conditions with its amount. It goes with the device that made it, unless the step or act that takes it away names those that stay.
- **A standing order holds its amount out of the limit of the device that made it, for as long as it stands.** Making it renews that device's card in the same act, with a limit in this asset that is lower by the amount. It can hold only what the device hasn't spent today. What the order lays then counts nowhere else, and no counter is touched.
  - *Why it isn't counted on the day it is laid:* a phone with a limit of 3 makes an order over 1. The next day it pays 3 itself, somebody sets the order off, and 4 have gone out. (Found by ade5's search. With this rule never more than the limit in one day: 576,756 states, a limit of 5, 3 days, up to 4 orders. Not searched: card devices beside orders, switching on again, two assets, and entries dated back over midnight.)
  - **An order for more than is left of the limit** takes what raising a limit takes: both proofs, or an ask that waited. Then it hangs on no device and holds nothing. If the card has no limit in this asset, nothing is held either.
  - *Setting it off* reads the order and the row of its device, and never a card. It lays once in a period; periods begin at midnight UTC, and the shortest is a day. The order keeps the last day on which it laid.
  - *Ended by its own device,* it gives the limit back. If it has laid today, the amount counts as spent today. Ended by another device, the limit stays lower until a step or the wait raises it.
  - *Its device is off:* it lays nothing. When a step switches the device on again it goes on, and the client shows it before that step is signed.
  - **When a step takes the device away, its orders end, unless a staying device takes them over by signing the step itself.** Then they are held out of that one's limit. If naming a staying device were enough, a thief's step could hang their own order on the owner's phone, and it would go on unnoticed after the thief's devices are gone (a1d003's search: 1 to 2 a day). A client shows, when devices are removed, which orders end and which stay.
  - *A limit that is lowered later* doesn't end an order. Wherever limits are added up over devices (§4.5), what orders hold is in the sum.
  - *The price:* an order for each month holds its amount every day.
  - **The client says so before anybody signs,** if an order would hold a quarter of the device's limit or more, and offers the other way at once: "Confirm with passkey and recovery code: this phone's limit stays 1,000" or "Let it count against this phone's limit". With both proofs the order stays when the phone is switched off or removed, and any standing device can end it; the dialog says that too. Whoever hasn't the code at hand asks with one key, and the order stands after the wait.
- *A permission with an amount for each day* is such an order, laid into a row ([17-LAWS.md](17-LAWS.md) §2). As long as permissions have a form of their own, they count on the day something is taken by them, in the limit of the device that gave them, and they end or are taken over like orders. (Searched with 2 permissions over 3 days: never more than the limit in one day, and nothing goes out once the thief's devices are off. Passing a permission on is only reasoned.)
- Where there is a price (§8), one of the two should be the asset fees are paid in. Without it the device can sign, but can't pay a fee.
- **Fees count, also for a refused transaction.** Otherwise a stolen device could empty the account through refusals.

**What a limit does not cover: anything a contract pays out because this device signed.** That needs `act`. So the promise "at most its limit a day" is made for devices without `act`, and a client says so when it gives a device both.

**The day** is `floor(now / 86,400,000)`, a day in UTC, for everybody alike. A person's time zone would be one more thing somebody could change. If the day is later than the one in the row, both amounts start at 0. If it is earlier, which happens with windows and after a change of orderer, the entry counts toward the day in the row. So a day never opens twice. **Around midnight a thief can spend two days' limits in a row**, and a client says so.

## 6. The transaction

### 6.1 The body

`IntentBody` (Spec 03) changes as follows. The fields not named stay as they are.

| Field | |
|---|---|
| `rules` | is there already: null, or the hash of the only rules it is good under ([Spec 12 §6](12-CHANGING-THE-PROGRAM.md)). A price stands in the config, so whoever names the rules signs it too |
| `once` | is there already ([Spec 03 §2.1](03-RESOURCES-AND-AUTHORITY.md)). `at` is a person whose signature is there, or a contract whose answer takes the id |
| `salt` | new. 16 random bytes, from whoever draws up the body. All who sign or approve it sign them along, since they are in `txId` and `planId`. The ids of new objects follow from `txId`, and without the salt whoever is shown one could test guesses about the whole body |
| `payer` | new. `null`, or the person who pays the fee in place of the sender (§8.4). They are one of `requiredSigners` |
| `freezes` | new. 0 to 8 acts of freezing or releasing (§12), sorted by owner and asset |
| `signers` | 0 to 16 **persons**, sorted |

`validUntilMs` may be `null` only where `once.id` is for good. Otherwise it is no later than the end in `once.id`.

`txId = H("chronolog-ledger/tx/v3", CBOR(body))`. `planId` is made as today, with the new fields in it. Neither says which device signed or who enters it. **Neither leaves a row in the state:** that something happens once is the job of `once` alone.

The `signers` of a statement are persons.

### 6.2 A signature

```text
{ kind: "first", key: bytes[1952], signature: bytes[3309] }
{ kind: "main",  card, key: bytes[1952], signature: bytes[3309] }
{ kind: "daily", card, signature: bytes[3280] }              only by the sender
```

`card` is its 192 bytes. **What each one signs** is 32 bytes. In all of them `device` is the card's hash, and for a first key the person's id:

| Signature | Of |
|---|---|
| the sender's, for the whole | the entry's id. It covers the ledger's log and domain, the person, the chain with date and number, the whole transaction and the card |
| another signer's, for the body | `H("chronolog-ledger/tx-sig/v2", person, device, txId)` |
| for a statement | `H("chronolog-ledger/statement-sig/v1", person, device, digest)` |

So everybody signs with their own card, and nobody who passes something on can choose between two cards with the same key.

- **Another signer signs everything that has an effect:** `once`, the rules, the payer, the time bounds, and all else in the body or, by a statement, in the plan. They don't know yet who will enter it. The sender adds only their number, the date and the entry before. If two of the signers each enter the same body, the mark of `once` lets it happen once.
- **16 random bytes of the sender's own** are in everything a daily key signs, in the general form beside the number and the date. A daily signature depends on only 180 bits of its message, and somebody who has a say in the content could otherwise look beforehand for two contents that agree in them. Those who sign the body along know its `salt`, so that one is not enough here.

**A signature is right** if:

- `first`: §3 holds, and the ML-DSA-65 signature is right;
- `main`: the card names the person and the hash of `key`, the row under that hash starts with the card's hash, and the ML-DSA-65 signature is right;
- `daily`: the same for card and row; the entry's number minus the start in the card is 0 to 1,023; and the signature opens under that number to the root in the card. FORS is as in Spec 08: 15 trees of height 12, 1,024 numbers a key, the 15 values each with its path from below, then the path to the root. The rules check it themselves in about 215 compressions, and the host is not asked.

**The sender's number** is checked beside that (§4.6). A device takes the next number for everything new. When it makes a payment again, §10 says which number and which `once` it takes.

### 6.3 The whole

```text
Payload     = { evidence: [ bytes ], transaction: bytes }                       at most 16 pieces of evidence
Transaction = { body,
                sender: { person: Id, atMs, number: u32, before: null | Id, evidence: Id, salt: bytes[8], seen, signature },
                proofs: { topics: [ { topic, use } ],
                          signatures: [ null | signature ], statements: [ SignedStatement ] } }
seen        = null | { step: u32, height: u64, digest: Id }
```

- **The entry's id in the log is the transaction's id.** It covers everything above but `sender.signature`. So nobody gets a second id for the same entry by changing the signature.
- `atMs` is the author's date, `number` the device's running number and `before` the entry before it from this device (Spec 14 §4.1).
- `sender.evidence` is `SHA-256(CBOR(evidence))`. So the sender signs the evidence as well, and `transaction` alone still is what a step commits to. Whoever judges a step takes the hash as it stands and needs no evidence. A checkable ledger takes no findings, so there the list is empty and the hash is that of the empty list (`finding:not_checkable`). Thus evidence that does not fit can never make a step mean two things.
- `seen` is the last batch the sender's device had seen (Spec 09 §2). `step` is the number of the ledger's last step that this batch was made under. `null` where there are no batches.
- The separate list of keys is gone: each signature brings its key.
- **`topics`** names what the transaction reads, writes or adds to, by the rules of Spec 14 §3, at most 128. The sender signs it, so nobody can change it on the way. The body does not have it, so nobody else has to sign anew if the content of an object leads to another topic.
- `signatures` has one place for each of `requiredSigners`, in that order.

**One signature where one is enough.** If the sender is one of `requiredSigners`, their place in `signatures` is `null`, and their signature on the whole counts for the body too. It must be `null` then, so there is one way to write it. In any other place `null` is refused. This gives nothing away:

- the entry's id covers the body with its `requiredSigners`, so the sender has signed that they are a signer, and what they agree to;
- the three messages are made with different texts. Nobody can take this signature out and present it as one for the body, for a statement, or under another sender;
- the device needs the rights for both, the fee and the body.

**The sender need not be one of `requiredSigners`.** Then they only carry it, and pay the fee unless the body names a payer. They need `pay`, and only if the fee is above 0; contracts do not see them, and the plan is the same whoever sends it. So a shop can pay its customers' fees without its signature counting as a yes in some contract. The others sign the body first, and the sender signs last.

### 6.4 `admit`: how the program says what is valid

No carrier signs an entry. The program says from the bytes alone what makes it one. This is a message beside `bound`:

```text
admit  { config, place, payload }
 → entry { id, by, device, before, number, atMs, fromMs, untilMs, seen, fuel, signatures }    or    refused { code }
```

- `by` is the sender's id and `device` what stands for their card in §6.2. With `before`, `number` and `atMs` the log checks the device's chain (Spec 14 §4.1). `run` and `judge` get `id` as `fact.id`, and `fact.author` is left out. `fuel` is what `bound` says.
- `signatures` has at most one item, the sender's `{ key, message, signature }`. A daily signature is checked by the module, and the list is then empty.
- **An entry is valid if `admit` takes it and that one signature is right.** Every member comes to the same from the same bytes. Whether the key belongs to a device of the person depends on the state, so that is part of the outcome.
- `admit` refuses: a payload that does not decode or breaks a limit on its parts; another log or domain (`intent:wrong_domain`); evidence that does not fit its hash; `null` in a place where it may not be.
- **The other signatures are judged in the second stage** (§7), at the sender's cost. If a wrong one made the entry invalid, somebody could have 16 signatures checked for nothing.
- A second function of the program names the topics (Spec 14 §3).

An accepted entry does not say who passed it on, and nobody can tell. That is right: passing on is a service and gives no power.

Private domains keep their sealed envelope, which has a carrier. The payload in it is the same, and the carrier's signature plays no part in the rules.

### 6.5 Acts on a person

They have the form of §4.2, and a body never holds one. A name in `requiredSigners` therefore always means a signature, for contracts, owners, `once.at` and `payer` alike.

- **The entry's id** covers everything but the signature in `pays`. Without a sender whoever enters it writes the date, so one act can come with several dates. That does no harm: it counts once by its `after`, and a member takes the same act only once, whatever its date.
- `admit` gives `by: null` where there is no sender. The yeses are then checked at the door against the person's row, and again in the outcome.
- **A device's yes counts by its place in the list** and brings no card. A helper's yes names the helper in `person`, and is by a standing device of theirs. Everybody counts once, however many of their devices sign.

### 6.6 The plain payment

One person pays another in one asset, signed with the daily key. That is nearly all that happens in a ledger, so it has a fixed form: 3,709 bytes, with 236 of them for the payment, 192 for the card and 3,280 for the signature. **Its fields, its place in the device's chain and its topics are in Spec 14 §4.** It stands in `Payload.transaction`, like any other, and `evidence` is the empty list.

- **What is signed is the entry's id.** It covers payment and card, with log, domain and person. So the same keys in the cards of two people never give one signature that counts for both.
- **What the salt is for** stands in Spec 14 §4.
- **No transaction can be read in both forms.** The general form is a CBOR map, whose first byte is never `01`. In CBOR `01` is a whole number that ends there.

**It is carried out if all of this holds, and otherwise refused for free, with nothing written.** There is one stage. **The order counts, from top to bottom and within a row from left to right**, so that everybody refuses with the same code.

| | Check | Refused with |
|---|---|---|
| 1 | The form, already in `admit`: the length; the card's form (§2.2); an amount above 0; a number from 1 to 2^31 − 2; payer and payee not the same; no evidence | `payment:malformed` |
| 2 | It was signed for the rules in force, or for earlier ones of this ledger and not for those only (Spec 12 §6) | `intent:other_rules` |
| 3 | Its count is within the ledger's `maxFuel` | `bounds:exceeded` |
| 4 | Now is within the minutes it names, and not after the end in `once.id` | `bounds:not_yet`, `bounds:over`, `once:ended` |
| 5 | The device's row has the card's hash; the number is above the one in the row, by 1,024 at most, and within the card's 1,024; the signature opens to the root in the card. Then the device is not off, it has the right `pay`, and its limit allows amount and fee together | `person:not_a_device`, `person:number`, `auth:invalid_signature`, `person:not_allowed`, `person:over_limit` |
| 6 | If it is not among the free ones: it may cost the fee; the fee is in this asset | `fee:not_agreed`, `payment:other_fee` |
| 7 | The payer's balance is not frozen; it has amount and fee together | `asset:frozen`, `account:insufficient` |
| 8 | There is no mark for `once.id` in the payer's topic | `once:used` |

- Amount and fee are added exactly, without cutting anything off, since a fee can be larger than 16 bytes. A sum of 2^128 or more is more than any account has, so it is `account:insufficient`.
- The account that fees go to may be the payer's or the payee's own. Then amount and fee are booked one after the other on the same row. The payer needs both together all the same.
- The payee is not looked at. Whoever has never been seen here, and whoever is frozen, can be paid.
- In an asset other than the one of the fees, one pays with the general form, unless the payment is among the free ones.

Then the balances, the device's row and the mark of `once` change, and with a price the account the fee goes to or what is used of the free transactions.

**Nothing happens twice:**

| What is repeated | What stops it |
|---|---|
| The same bytes | the running number |
| The same payment, signed anew by any device of the person, for new rules or a later minute, in either form | `once`: it takes over the whole id |

**What the payer sees.** The person picks a payee by name or id. The device shows who is paid, how much of which asset, the fee, and until when.

Everything else goes in the general form: several payees or assets, somebody else paying the fee, objects, contracts, permissions, a signature by the main key. So does a payment that somebody asks for by a request at home (§8.6), and `Carried` does not take a plain one.

## 7. Two stages

Every transaction in the general form runs in two stages. (A plain payment has one, §6.6.) **Stage one is `pay`. Stage two is today's transition, on the state that `pay` left.** A refusal in stage two undoes stage two and nothing else.

### 7.1 `pay`

In this order, and within a row in the order of the codes. Each of these refusals is **free**: nothing is written.

| | Check | Refused with |
|---|---|---|
| 1 | Size and form, as `admit` | as there |
| 2 | `rules` is the hash of this module and config, or of earlier ones of this ledger if this program reads their form (Spec 12 §6) | `intent:other_rules` |
| 3 | What it counts is within the ledger's `maxFuel` | `bounds:exceeded` |
| 4 | Time: from `validFromMs` to `validUntilMs`, and not after the end in `once.id`, which may be at most 32 days ahead | `bounds:not_yet`, `bounds:over`, `once:ended` |
| 5 | On a checkable ledger: the whole size of Spec 07 §7.2, and no import or finding that it does not take | `bounds:not_checkable`, `import:not_checkable`, `finding:not_checkable` |
| 6 | The sender's device, number and signature (§6.2). Then, if the fee is above 0: the device has the right to pay, and its limit allows the fee | `person:not_a_device`, `person:number`, `auth:invalid_signature`, `person:not_allowed`, `person:over_limit` |
| 7 | If it is not among the free ones: the sender is not frozen in the fee's asset (§12) and has the fee | `asset:frozen`, `fee:not_paid` |

**First who it is, then what they may, then what there is.** Before the signature is checked, a refusal says nothing about the person that isn't in the entry itself. The limit on the whole transaction comes after conservation (§7.2, item 6), since only then is it known what comes back.

With a price, `pay` then takes the fee from the sender, or counts the work toward what is free for them, puts a fee into the account that the config names, counts it toward the device's limit, and writes the entry's number in the device's row.

**With a price of 0, `pay` writes nothing.** A refusal then leaves the root as it was and is no step. The number is written if the transaction is accepted.

### 7.2 The rest

Spec 03's stages as they are, but for this:

1. A mark for `once.id` at `once.at` refuses it (`once:used`).
2. The other signatures of the body that are there, in order, and then the statements'. For each its person, device and rights. The sender's signature was checked in `pay`. If they are a signer too, their device must also have the rights that the body needs (§2.4).
3. If the body names a payer who isn't the sender: they pay the fee and the sender gets it back (§8.4). If they can't, it is refused like the sender's own in §7.1.
4. (An act on a person has none of these stages. It is judged by §4 alone, and an act that is refused writes nothing but its fee, if there is one.)
5. Everything else as today. Owners, holders, grantors and issuers are persons who signed.
6. After conservation: each limited device's `out` (§5), fee included.
7. The commit also writes the rows of all limited devices that signed, and the mark for `once.id`. **A mark is written only here**, so only when the transaction is accepted, and never by a refusal that is charged. **The row of a device that an act has removed or renewed stays as the act left it**, or a device that pays and removes itself would get its old row back. A renewal starts from the row as `pay` left it, so the fee stays counted.

**Predicates see the balances after the fee.** The fee is in no list that a contract sees: it is not a withdrawal of the transaction, and the account it goes to does not show it as money coming in. So no contract can mistake a fee for a payment.

What a transaction did is answered from the log's list of outcomes, and not from a row in the state (Spec 15 §2).

## 8. The price

### 8.1 Why

Where anybody can make keys for nothing, a limit for each author limits nobody, and a flood crowds out everyone else. So an open ledger charges for the work a transaction asks for. How many units of work are free for whom, and the ceiling for what a plain payment may ever cost, are in Spec 14 §3.

*What is built is [Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md), and simpler: the author of an entry pays, names the most it may cost beside the transaction, and has a share for nothing as a member of the log. Where this section says otherwise, it is a design for the table of people, and has to give way when that is built.*

### 8.2 In the config

```text
price: null | { amount, asset, to }
asset: Id   | ["resource", definition]
freezer: null | { who, freshMs }
issuer, to, who: Id | ["creator"] | ["account", i]
```

- **`null` is a price of 0.** An `amount` of 0 is refused as a config, so there is one way to say it.
- `amount` is what 1,000,000 units cost, in the smallest part of the asset.
- `asset` is any interchangeable resource of this ledger: its own unit as a rule. The names are those of a genesis (Spec 05 §4), so that a binding can be the same in every log. A resource is named by its whole definition and not by its place in the genesis, because its id follows from that and the log (§12.1), and `run` is not given the genesis. If no such resource is defined, nobody can pay and nothing gets in but what is free; `trial` shows that before anybody binds it.
- `to` is an account like any other. The money is not destroyed, and whoever may spend from there can hand it out. It can be the account of a treasury.
- **Who sets it:** whoever can change the config, with its waiting time (Spec 12 §4). Everybody sees a new price coming. What was signed before pays the old price if that was lower, since `rules` says which one it was signed for (Spec 12 §6).
- A price needs somebody who closes (§1). Otherwise everybody could date an entry into a time when it was free.

### 8.3 What is charged

`fee = ceil(amount × declared / 1,000,000)`. `declared` is the transaction's count by Spec 03 §2.2: everything that its bytes and form tell, and for its predicates the limits it names and not the steps they take. It is what `bound` says of a valid entry. So the fee is known before anything is judged, and the device shows it before the person signs. **No highest fee is named:** `rules` fixes the price, and the sender signs every byte the fee is computed from, the evidence through its hash. Nobody can make it dearer. A product over 2^256 − 1 is refused (`fee:not_paid`).

### 8.4 Who pays, and what is free

**The payer named in the body pays the price when it is carried out. When it is refused, the sender pays, up to the ceiling in the genesis.** Without a payer in the body the sender pays both. Otherwise one signer could enter the same body ten times at the others' cost. So nobody is charged for something they did not sign: a named payer has signed the body, and the sender the whole.

| | Fee |
|---|---|
| Accepted | charged |
| Refused in stage two: a wrong signature of another person, a consumed object, a contract that says no, a repeated request, a named payer who has too little | charged to the sender, since the work was done |
| Acts on a person that §4.7 names, accepted or refused | free |
| Any other act on a person, refused | charged to whoever stands in `pays` |
| Refused in `pay`: outside its time, other rules, a number that does not count, too large to check, an import the rules don't take, too little money, a balance frozen in the fee's asset, a sender's device that was removed | free |
| No room left in the batch | neither. The entry waits for the next one (Spec 11 §5) |
| `late`: kept out for longer than the domain's window | free. It never reaches the rules. The person signs again, with the same `once` |
| A wrong signature of the sender, or bytes that are no transaction | free. It is no entry |
| `program:work_limit` | free. It means that a price in the table is wrong, which is not the sender's fault |

**What limits the free ones?** They cost nobody money, so they have to be cheap, and they have to stop early:

1. **Each link has a limit**, before any signature is checked: bytes and entries a second from one connection, and a number of failures after which the connection is closed. The cost falls on the neighbour who passed it on, not on the sender it names.
2. **In this order**, the cheap things first: size, form, log and domain, `rules`, expiry, whether the id is known, `bound`. All of that takes no signature check and no look at the state.
3. **A look at the member's own settled state**: does the row have this card, is the number above its number, is the money there? This is `pay` without the signature, as the query `ledger/admit/1`. An entry that fails is not passed on.
4. Only then the signature, once for each entry. The result is kept by the entry's id and the hash of the signature.

Whoever orders or lists entries does 3 again on the newest state they have, and leaves out what fails. Where several members order in batches, forced inclusion (Spec 10 §8) can demand an entry only if `pay` would take it on the state of the batch it is demanded from, which every member judges alike. So nobody is made to carry somebody's refusals.

**Free acts have a limit of their own** (§4.7). Each member, and whoever orders, keeps to this at the door. It is no rule of the ledger:

- First comes a look at the state, without checking a signature: do the keys in `yes` stand in the person's row, are they enough for this act, does `after` fit, and is there something to do? A card device stops here.
- Then the signature. Only what is really signed by the device counts toward its limit, so nobody can use up somebody else's.
- **At most 16 refused acts a key and day** are looked at. After that its acts wait until the next day. Each key has its own count, so a thief's device never holds up what the owner signs with another one.
- What is refused on the newest state is not ordered or listed. One can still slip in if something changes at the same moment. Then it is refused for free.

What gets past all this comes from an account with money or with free transactions. A sender can still send many entries at once of which the account can pay only the first. So whoever orders adds up a sender's fees within a batch and leaves out the rest.

### 8.5 Why no entry is charged twice

**A refusal that is charged moves the device's number** (§7.1), so the same entry is dead from then on. That needs no list of charges and no window, and holds across every change of price, config or program, since the number stays in the device's row.

- An entry whose id is in the log already is not taken again.
- The acts of §4.7 move no number and are always free. Once one was accepted there is nothing left for it to do, and it is refused from then on.
- A charge goes back together with its batch when that is given up after a change of orderer. The entry can then be charged anew, and has still been charged once in the history that counts.

*To be proved:* no entry is charged twice, in any run, also across changes of the config.

### 8.6 Private ledgers and vaults

- **A private ledger** knows its members, and its price is `null` as a rule. The carrier of the envelope is a member, and the bound for each author works.
- **A ledger that vaults check** can have a price or not. Without one, nothing changes in Spec 07.
- **With a price, a charged refusal is a step like any other.** It has an input, a root before and a root after, and a post has to list it. `Step` shows it as it shows an accepted one. The clock counts it.
- **`Refused` then means: refused for free.** That is, `pay` refuses the transaction on that state. If `pay` takes it and stage two refuses, the finding does not hold, for the ledger should have charged and listed it. **So nobody can answer a request with "we left it out because it would have been refused".** If it was carried out or charged already, its number is no longer above the one in the row, and `person:number` is a true `Refused`.
- **A request with a time limit.** `Carried` today takes only transactions without one, and now nearly every transaction has one. So `Carried` tells `untilMs`, and the request holds only if it is `null`, or at least `includeMs + 2 × closeMs` after the request. Otherwise the signers could wait until it runs out, and then truthfully show a refusal: they post nothing for `closeMs`, which is when closing can begin, and then a state from after the entry ran out, which would open the vault again. With the second `closeMs` the vault can be closed for good first. Whoever asked has to begin closing as soon as they may. An end in `once.id` is at most 32 days ahead. **So a vault is opened only if `includeMs + 2 × closeMs` and a day for the asker fit into that**, or its requests use an id that is for good.
- **The device that signed the requested transaction signs nothing more in this ledger until that transaction is final here.** A later entry of the same device would move its number past the requested one, and then a refusal would be true.
  - As a rule that takes seconds. Once it is final its number has counted, and nothing later can harm it.
  - If the signers hold it back, the device waits until the request is answered or the vault closes, which can take days. The person's other devices go on in this ledger, and this one goes on in all others. A client holds to this by itself, and says why.
  - *Leaving the number out of `Refused` instead does not work.* Then whoever asks could sign a later entry on purpose, so that the signers can neither carry out the requested one nor refuse it, and the vault would open against honest signers.
- Money for the fee is the sender's business. An exit whose sender has too little is refused truthfully.

## 9. Size and count

### 9.1 The size of a step (Spec 07 §7.2)

**Which rows count follows from the form alone**, so it is known before anything is read:

- the sender and each person whose signature is there, for the body or a statement: their device's row. Each once;
- for an act: the person's row, the row of each device that comes, goes, is switched or renewed, card devices included, and for each helper who signed their person's row;
- for each entry in `freezes`: the asset's definition, and the holder's row in `freezes/<asset>`;
- the mark for `once.id`, but for an act on a person, which has none;
- for a plain payment: the device, the two balances, the mark, and with a price the balance the fee goes to and what the payer has used of the free transactions;
- in the general form: each balance that the body names, and with a price the sender's and the payer's in the asset of the fee, the one it goes to, and what the sender has used of the free transactions. One that is named anyway counts once.

**One kind of row does not follow from the form:** for each row that was laid, the place of its owner (§12.3) in `freezes/<asset>` if the asset can be frozen, which its id says (§12.1). What was laid never changes its owner or its asset, so still nobody but the author decides whether a request fits.

**What each row weighs depends on the paths of the new tree** and is written in here once that is built (§18). The bound stays 524,288 bytes, and the largest cases to be measured against it are: a step with 16 new devices, 16 removed, new helpers, 16 old cards and the yeses of two proofs, 16 devices and 16 helpers; eight freezes by a treasury, agreed by 16 statements; home's committee handed over by 58 (Spec 07); and takes from as many rows of others as fit, each in an asset that can be frozen.

**The worst case is not an act but statements.** 16 statements can have 16 signers each. That would be 272 signatures and 1.5 MB, which does not fit into the bound, nor into the 1 MiB of a part. So a checkable ledger refuses by its form what is too large (`bounds:not_checkable`), and only its author decides that.

### 9.2 The count (Spec 03 §2.2)

| New price | Units |
|---|---:|
| Each byte of `transaction`. It covers cards, keys and signatures, and checking a daily one | 1 |
| Each device or person whose row is read or written, each balance, each mark, each entry in `freezes` | 1,000 |
| Each mark that is for good (§10), beside the 1,000 | 3,000 |
| `pay` with a price, beside its balances | 3,000 |
| Each device that a step or an act adds: its later removal by an entry of its own | what that entry counts |
| A step, if none is paid ahead: the next one (§4.7) | what it counts itself |

The largest act counts about 160,000, and 512 KiB full of signatures about 600,000 (calculated with the form before this one, which differs little). All of it is far below 4,000,000. The whole count is known from the bytes, so `bound` answers for `pay` as for the rest.

## 10. Doing things once, and the person's secret

A request that is made twice must happen once: a click repeated, or the same bill paid from the phone and from the window. `once` sees to that if both have the same id (Spec 14 §3). So the id follows from the name of the thing, in every ledger alike:

```text
once.id = end ‖ the first 28 bytes of the id that Chronolog gives the request: the hash of log, person, name and end
```

The person is in it, so two names of one human who pay the same bill don't show the same id.

**Nothing secret is in it.** So every device of a person comes to the same id, also a new one after all others were lost. *What that costs:* whoever may read the ledger can test whether somebody's request had a certain name. They see who paid whom and how much anyway. **Where the name would tell more than that, whoever writes the bill puts 16 random bytes into it**, and all the payer's devices get them with the bill. The kit does so unless an app says otherwise. Whoever cannot read the ledger learns nothing, since every transaction has a salt and what they may be shown rests on that.

*Payments that hide who pays* need more: with a plain hash, whoever knows a person and guesses a name could see from the mark that they paid. There the mark has to come out of the proof, made with the person's secret (Chronolog's `PROOFS_BY_DESIGN.md` §3.2). Their form is designed in §10.1, and nothing of it is built. **Owner:** the ledger session for the payment's form, its marks and what a person sees; whoever writes `PROOFS_BY_DESIGN.md` for the proof. **Neither they nor a hidden "balance at least so much" for assets that can be frozen:** a payment in one shows that its holder isn't frozen, and that names the holder (§12.2). **Condition:** no ledger offers them before the points below are solved and tested with real proofs, also after a device was removed and after all were lost. Until then the payment screen says that everybody who can read the ledger sees who pays. What is known of them:

- *Their marks lie apart,* in a map that only an entry with a valid proof can write to. In the payer's topic a mark would name the payer. And nobody can check that a plain `once.id` is the hash of a name: in a shared map, whoever sees a hidden payment on its way could use up its mark with a payment of their own.
- *They need a form of their own,* since the card and the entry before give the payer away.
- *The same bill after a change of secret.* A mark that comes out of a proof is made from a secret of the person, and the current one changes when a device is removed. Then the same bill would get a new mark and could be paid twice. **So a person has two secrets for each log: one that changes when a device is removed, and one that stays.** Each has a digest of its own in the person's row. The one for the secret that stays is written once and never changed, so nobody can take another one to be counted twice. The mark is made from the one that stays. *As far as it is:* the proof exists. It shows that somebody in that list has a certain right, and which mark their lasting secret gives. **It says nothing about a payment:** neither the amount nor that the payer has it. It has passed its writer's forgery tests: 1,438,772 changed cells over six tables, none accepted that shouldn't be, 360 of them tried as real proofs too. For up to 1,024 people it has 330 KB and takes 184 ms, one step more than an ordinary right. That was measured natively on a busy server; in a browser this one has not been measured, and no proof on a phone. **Nobody outside has reviewed it, so nothing may rely on it yet.** It keeps people from paying twice by mistake. (Measured with both secrets in one digest, before this was decided on 2026-12-23.)
- *Open: a removed device* still has the secret that stays. Under a state from after its removal it can no longer prove anything (under an older one it can, for as long as somebody still takes that state). And it can test whether the person paid something whose name it guesses.
- *Open: all devices lost, and Home not recoverable.* Then the secret that stays is gone, and nothing recognises the old marks. So hidden payments are only offered where that secret is sealed to the person's group in Home, and a client says before the first one: "If you lose all your devices and can't recover your Home, this ledger will no longer recognise bills you have already paid. You could then pay one twice." This only guards a person against their own mistake, so nobody else may rely on it.
- *The end can be read,* so it has to be one of a few set times.

The name is the app's: at most 1,024 bytes that name the thing wanted. `end` is 4 bytes, in minutes (Spec 14 §3).

- **The end belongs to the thing and not to the try**, such as the day until which a bill can be paid. So every device comes to the same id. An end counted from the click would give the phone and the laptop two ids, and the bill could be paid twice.
- **If the thing has an end within 32 days, that is the one**, and the mark goes with it. The app has to name it, or say that there is none.
- **For good (`ff ff ff ff`) only if the app asks for it**, because the thing has no end or a later one. Such a mark is a row that stays, so it has a price of its own (§9.2).
- **After the end, the id protects no more.** An app that still wants the bill paid first looks in the person's history whether it was. Only then does it give the thing a new end. The kit sees to it that the old try can't go through as well ("Paying again" below).
- For a request that no other device ever has to repeat, `once.id` is an end of the kit's own and 28 random bytes.

**A request is repeated with the same `once.at` too**, which is the person as a rule. The mark lies there and nowhere else.

**Paying again.** Nobody has to think about ids or numbers, since the kit decides:

| When | What it signs | What stops the old try |
|---|---|---|
| The end in `once.id` is not over | a new entry with the same `once` | the mark |
| The end is over, and the device's row is still below the number of the old try | **a new `once`, and the same running number as the old try. At once** | the number: of two entries of a device with one number at most one ever counts |
| The end is over, and the row has reached that number (by a later entry, or because the old try was refused and charged), or another device pays | a new `once` and a new number, after a wait | nothing but the wait |

- **The second row is the usual case**, such as somebody at a till whose payment ran out. It needs no wait and holds in every history of the ledger, also after any change of orderer: whichever of the two comes first moves the row to this number, and the other is refused for free. The new entry names the old try as the one before it, so the device's chain doesn't fork.
- **A daily key signs with one number at most 4 times**, by the kit. That leaves room below the 8 of §4.6 for a disk that was copied. After that the third row holds.
- **The wait of the third row:**
  - With one orderer or a committee, until this device has held a batch dated after the old end for as long as the app wants, by its own clock. That is an hour by default, as for anything that pays out by itself (Spec 09 §4). If the ledger changes its orderer later than that, the old try could still come in, and both would be paid. After the ledger's waiting time, 7 days by default, no device goes back that far by itself.
  - Where members make entries final, only until the refusal is final, which takes seconds. Nobody orders there, so no change of orderer gives anything up. If more members lie or are lost than the ledger reckons with, the old try could come back, as any final payment could then go.
- *To be proved:* a device has at most one entry with the same number that counts, in every history. (It follows from theorem 7 in §15.)

**"There is a mark" does not yet mean "it was paid".** A stolen device signs as the same person, and can use up the id of a coming bill with a tiny payment. So before a client says "paid", it looks at the transaction that the mark names by its id, and compares what it did with what was wanted. If it is another one, the client says so and takes a new name. *A mark therefore holds the id of its transaction.*

**The person's secrets** prove who somebody is without giving a name (`PROOFS_BY_DESIGN.md` §3.2). Only what is hidden needs them (§10.1, §10.2). They are two times 32 random bytes for each person and log: one that changes when a device is removed, and one that stays. They are never derived from a device's key, or they would go with the device. **Which one is current stands in one place, `seat` in the person's row, and the lasting one beside it.** The rules never see a secret.

**The list that hidden proofs rest on is worked out from these rows,** and no entry writes to it. It has one seat for each person of this ledger, with this ledger's keys. Chronolog's `seats` has one for each account, which a public ledger never names; the code that makes a seat is the same (`seat.rs`).

- **It says "somebody of this ledger" and never "one human".** Where people act under names, each name is a person here, so one human has several seats. Whatever is scarce, such as a vote, a validator's place or free payments, is counted by a mark that comes from the list of those who admit people ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §1).
- *When:* with each batch, or each closing where members vote. Its root is signed with the rest. So no payment waits for a seat. Whoever is new pays by name at once, and hidden once the next root is signed.
- *Numbers go by the order of the entries,* by date and then id where there are no batches, and never by where somebody closes. Otherwise two devices that close at different points would have two lists for the same entries. No number is ever given to somebody else.
- *Only a ledger that offers something hidden* keeps such a list.
- *Open: how old the state under a proof may be.* That long, and until the next root, a removed phone can go on paying hidden. It has to be a fixed short time, longer than a slow phone takes for a proof (not measured). "Not older than the last time a seat was emptied" would let anybody void all others' proofs by removing a device of their own.

**How a device gets it.** Chronolog's group of the account seals content to all devices of a person. The person's secrets are kept there, all of them in order, and with them the cards of the devices, the lists a step replaced, and the steps that wait. A device that is added is taken into that group and gets everything in it. Nobody else does, no helper and no administrator. *The ledger needs of Chronolog that this group follows the person's list of devices: it takes in who is added and puts out who is removed.*

**The daily key and the end of the device's chain are not kept there and go into no backup** (Spec 14 §4.1).

**When a device is removed, its proofs have to end too.** The entry that removes a device, or switches it off, also empties `seat`, until one of the devices that stay writes a new commitment, unasked (`seat`, §4.2). `lasting` stays. A device that is switched off can't. The removed device keeps the old secret and can prove nothing under a later state. Helpers who recover a person cannot make a secret for them, and the first new device does.

**"I lost this phone" is one act for the person.** It is a step in their account. Their other devices then do the same in every ledger, each with the keys of that ledger. Which key is which device there stands in the person's own private log, and Home shows where it isn't done yet.

- *Switched off at once* everywhere, by any device, without waiting for the account.
- *With one key,* the device asks in the account and in all ledgers on the same day, and carries the step out in a ledger only once it is in force in the account. Otherwise the wait would come twice.
- *What it costs* (reckoned): with passkey and code 10.5 KB of signatures for each ledger, and one use of the passkey for all of them.
- *What it can't hide:* ten removals within a minute let somebody who watches all ten ledgers guess that it's one person.

### 10.1 A payment that hides who pays whom, and how much

*Design of 2026-12-23, attacked and sized by aba5 (`PROOFS_BY_DESIGN.md` §10.6). A trial circuit is measured, nothing else is built, and no ledger offers it (condition above).* Names that nobody can connect with a person are worth little while the money between them can be seen.

**In one sentence:** a device makes its money ready beforehand, with a proof; paying is then only a signature.

**It is on unless a ledger switches it off in its config** (the user, 2026-12-23), and then it is the usual payment and not an extra: money lies in coins, and a balance under a name is what somebody chose to show or what a contract needs to see. *Until the condition above is met it is off everywhere.* If it is switched off later, nothing more goes in, and what is inside can still be spent and taken out. Nobody loses a coin by a change of rules. (A currency bought with money that is paid without anybody seeing it may be restricted by law in some places. That is for whoever starts a ledger to find out.)

**Four things, and all are hashes:**

```text
value = H(asset, amount, 32 random bytes)
to    = H(person, 32 random bytes)                                     a sealed name
coin  = H(H(values), to, what made it)                                 worth the sum of its values
mark  = H(own, what it is for)                                         for a coin, or for "day, j"
own   = H(lasting secret, person)
```

- **To pay somebody it takes only their id.** The person's row says which lasting secret belongs to it, once and for all.
- **The ledger makes every coin itself,** from what the entry shows. That needs no proof and reads nothing from the state, so a coin is an *add* and conflicts with nothing. An ordinary payment can make one too: it pays an open amount to a sealed name.
- *All coins lie in one list for all assets,* so that a rare asset hides in the same crowd.
- *Whoever paid into a coin can't tell when it is spent,* since they don't have the secret for its mark.
- *What made it is in the coin:* the hash of `Ready` without the proof, or the purse and which half, or the signed act and the place in it. Otherwise a payer could make two coins with one mark, and the payee could spend only one. *Not the entry around it,* or whoever combines would change the coin its owner expects.
- *The person is in the coin and in the mark.* Otherwise whoever has a stolen phone could give a person of their own the stolen secret, and after the removal go on spending the coins, or use up the owner's passes.

**1. Making ready: a purse for one payment**

```text
Ready = { log, domain, rules, atMs, root, marks: [ Id ], fee, purse: { key, values, passes, back: to, undo: Id }, rest: { to, values }, proof }
```

- **The proof shows:** each mark belongs to a coin under `root`, or to an empty one. All these coins are for one person, whose current and lasting secret it knows. **`back` and the rest are for the same person,** or a thief would send themselves the rest, past every limit. The purse holds one asset, what goes in equals purse, rest and fee, and every amount is below 2^128. The purse keeps to the limit, and its passes and `undo` are right (below).
- **The rules check** that the fee is the ledger's price to the unit, or a thief would send everything out as a fee, and that no two marks in it are the same.
- **A purse holds such amounts that every sum can be paid from it,** 1, 2, 4, 8 and so on, *and as many empty values,* mixed. The rest becomes a coin again.
- *It is a row* ([17-LAWS.md](17-LAWS.md) §2) that only its key can take, and that once. **Any device of the person can send it back whole,** also one that didn't make it: `undo` is H(H(own, purse key)), and whoever shows the inner hash sends all of it to `back`. That needs no signature, since it goes to the owner in any case. Otherwise a thief would make purses whose keys only they have, and pay from them for a week after the phone was removed.
- **One form only:** two coins of 16 values and a small one go in, since that is what each payment leaves. Missing ones are empty.
- **It is done while nobody waits,** as soon as money has come. **Many such proofs are combined into one** before they count, and the members check that one. Whoever combines needs no secrets and can't cheat. They can leave somebody out, who then goes to another or sends their proof whole.

**2. Paying**

```text
Pay = { log, domain, atMs, purse, pass, which: a bit for each value, to, note, signature }
```

- **Half of the values go to `to` and the other half to `back`,** always, so not even their number tells anything. The ledger makes two coins.
- *To a person or a contract by name* the payer opens the values, and the ledger adds them up. That is the way out.
- *All back:* `undo` opened, without a pass and without a signature (above).
- There is no sender, no card, no number and no entry before. The fee was paid with making ready.
- **It has some 7 KB** (reckoned): an ML-DSA-65 key and signature 5.3, and a note sealed to the payee with the random bytes of their values 1.9. A purse is one whole row, so it gets votes at once (Spec 10 §3).
- *The payee* checks that the note fits the values. A false one loses the payer's money and gives the payee nothing, so they see at once that they weren't paid. How a device finds its notes is below. What one's coins hold is also kept in the group of the person's devices, since a coin whose content is lost is lost.

**3. Buying and paying out, without the person showing**

Whoever sells an asset for money, or pays out money for it, is called the *desk* here. It knows the person anyway, from the purchase or the bank account.

- **Buying:** the device gives the desk a fresh sealed name. The issuer's entry makes the asset straight into a coin for it, or the desk pays it from purses of its own.
  - *Made for each purchase,* it needs no proof. Everybody sees that so much was made and when, and not for whom. Sold in a few fixed amounts, one purchase looks like the next.
  - *From a stock,* nobody sees single purchases at all: the issuer makes round amounts for the desk beforehand. What everybody can count then includes what isn't sold yet. The desk needs a purse for each sale.
  - The sealed name may be that of one of the person's names (§10.2), and the desk doesn't learn which. It signs a receipt with the sealed name and the amount *before* it is paid, so whoever gets nothing can show it.
- **Paying out:** the desk gives a fresh sealed name of its own for this one payout, and the person pays to it from a purse. So the desk knows whom to pay, and not which of their names had the money. Everybody else sees a payment like any other. The desk takes out and destroys what it got in round amounts, for many payouts together. *A payout is bound by the limit for a day like every payment.*
- **A sealed name is used once.** Used twice, it shows that both belong together.
- **What the desk still knows:** who bought how much and when, and who was paid how much and when. Together with a shop it can guess, if both lists lie in one place. **What helps are few amounts, each bought often:** with an amount that practically nobody else buys they guess right 93 times in 100, even after a week's wait; with one that is bought 20 times a day, 4 times in 100 after one day (aba5, reckoned). Waiting helps only on top.
  - *A client* buys rarely and much, and never because something was just paid. Nothing helps somebody who buys and then pays the same shop each week: after seven weeks nobody else fits.
  - *The desk* neither combines purses nor runs the relay. Whoever runs both a desk and a shop keeps the two lists where nobody can match them, and of the desk's only what the law asks for.
- *Whether a desk may pay out without knowing where the money came from* is a question of law in each country, and not decided here.

**The limit for each day.** Otherwise an open phone empties everything at once, and all of §5 is worth nothing.

- **A purse has one number *j*,** hidden, below the number of payments a day that stands with the person's limits, 32 if they say nothing else. Its passes are the marks for "day, *j*" for the next seven days, each sealed with random bytes. Paying opens the one for the day of its date. **The ledger keeps it until that day is over, and takes none twice.** So nobody pays more often than that in a day, however many purses are ready. A shop or a desk sets a higher number, and nobody sees who has one.
- *How much a purse may hold* stands hidden in the person's row (`daily`), beside that number: up to four assets, each with its amount. An asset that isn't there can't go into a purse. The numbers *j* are shared by all assets, so nobody needs an exchange rate. The limit holds for the person and not for each device.
- **Two purses of one person show nothing alike,** unless both have the same *j* and pay on the same day. The second is refused then, and whoever watches sees that the two belong together. So a client gives each purse a number that no other one has, and none that was used today.
- *Only a step changes `daily`,* and so only the person's keys. **Every change counts as a raise,** since nobody can see which it is: both proofs at once, or the wait, and never while a step can still be gone back over (§4.5). Whoever goes back gets the old one back with the list. *What that costs:* lowering it takes as long as raising it. Whoever is in a hurry switches the phone off.
- Without `daily` nobody can pay hidden. "No limit" is a hidden number like any other, so nobody sees who has none.

**How a payee finds their notes.** Trying all of them is 1.6 GB a day at ten payments a second.

- **Whoever asks for money puts a fresh sealed name into the bill,** and their device looks for exactly that one, through the relay. The payer also sends the note straight back over the way the bill came. (That part is reasoned.)
- **For a payment nobody asked for, the payer makes the sealed name,** and picks its random bytes so that it begins with a few bits that belong to the payee on that day, `H(person, day)`. The payee tries only the notes that begin like that. It needs no field, and at 8 bits some 256 hashes.
- **What a device makes for itself has random bits,** in a bill and above all for the desk. Otherwise the desk learns 8 bits of the person with each purchase, and two purchases are enough to find one among 10,000 names.
- *How many bits* follows from the traffic of the day before last: so many that each group still has at least 2,500 notes, which is 5 to 10 MB a day. In a small ledger that is none. It is a rule for clients: only the payee can see whether a payer kept to it, and whoever doesn't hasn't paid.
- **Each day's group is fetched through the relay, over a connection of its own.** Whoever serves it sees 8 bits a day, and otherwise knows the person after two days.
- *What it gives away:* whoever knows the payee's id can work out their group for every day. In groups of 2,500 it shows if somebody gets about 100 such payments on one day, or 18 a day over a month (aba5). That is fine for most people, and whoever gets many gifts does so under a name.

**A stolen phone** knows the secrets and has the keys of the purses that are ready. *Purses:* any other device sends them all back at once, also those the thief made. Until then the thief can pay from them no more than the day's limit. *Coins:* whoever removes the phone or switches it off empties the seat, and from the next signed root on it can make nothing ready. The devices that stay write a new commitment with the same lasting secret.

**What a fault in the proof could cost is bounded.** Money gets in and out in the open, and a row counts for each asset how much is inside. **No more can come out than went in.** So somebody who can forge proofs takes at most what others have in the list, and never makes money in the rest of the ledger. The conservation checker sees both ways and that row, and needs no proof.

**How long a proof stays:** as long as the ledger's waiting time, 7 days by default. A vote for what rests on it also promises that.

- Until then anybody can ask for it and check it. **A wrong one convicts everybody who voted for it,** since the entry holds its hash. What is final stays final even then. *Where a vault rests on the ledger,* it stays until nobody can dispute the step any more (Spec 07), and there a wrong one is undone with it.
- **After that, people go by the votes.** Whoever joins later can't check it, and nobody can show any more that it was wrong. What they still can check: that no more came out than went in. If more lied than the ledger reckons with, coins from nothing may be among the others, and then the last to take theirs out get nothing.

**What it doesn't hide**
- *Going in and out by one's own open row.* Whoever puts in 137 and takes out 137 an hour later under another name has shown both. Buying and paying out as above doesn't have that. The same goes for "everything I have". No rule can stop that. So a client proposes round amounts at different times, warns before "take out all", and says how many others have put something in since.
- *That and when somebody paid,* and the connection it came over. **Time is the real leak:** a purse made right after a payment joins the two, and so a whole month. So a client makes purses at random times and never because of a payment, and sends unused ones back at one set hour that all clients share.
- *A purse and the payment from it belong together,* in the open. So whoever took a purse in for combining knows which connection the payment came from. The client hands it in over a connection of its own, at another time, and each purse alone. Following money ends at each coin: nobody sees which proof spends it later, or together with which others.
- *From whoever gets hold of the lasting secret,* a thief with an open phone for instance: which coins were spent when.
- *From an asset's issuer:* **an asset that can be frozen never gets in,** since nobody could then say whose coin it is. *It also holds the other way round:* an asset that can't be frozen never becomes one that can. So whoever issues it decides that at the start, for good.

**What it asks of people**
- *Money that has just come can't be paid on in the same moment.* It takes a signed root, a proof and the combining: minutes and not seconds (not measured). In a hurry the device hands in the whole proof, and everybody who decides has to fetch it.
- *Whoever has used up the purses that are ready waits as well.* So a client makes some ready ahead, as many as the person usually needs in a week. After its seven days a purse can only go back.

**What it takes** (computed by aba5 and perhaps off by a factor of three, except where it says measured)

- *Making ready:* about 2 s in Chromium for the form chosen here (estimated). *Measured by aba5 on a trial circuit,* on a busy core and with honest proofs only: 128 steps 2.0 s and 363 KB, 512 steps 8.0 s and 383 KB, checked in 13 to 17 ms. Whether it refuses forged ones hasn't been tested yet.
- *Combining* a hundred of them: 2 to 4 minutes on an ordinary laptop. A small ledger lives from its members' devices. At ten payments a second it takes some twenty laptops or two large servers, for speed and not for safety.
- *What everybody who decides on a payment fetches:* about 17 KB each when combined, 0.64 MB with whole proofs. At ten a second that is 15 GB a day against 550. **So before ku switches it on, the combining has to be there.**

**Open**
- *Measured sizes and times,* above all of the combining. Combined it has 0.4 to 0.5 MB (computed), so it would just fit into the 524,288 bytes of a step that can be disputed. If it doesn't, ledgers with vaults can't offer this.
- *How many values.* 16 beside 16 empty ones pay every amount up to 65,535 steps, such as 655.35 in cents.
- *The hash is BLAKE3,* keyed by use, as in the state tree. The new uses need vectors for Rust, JavaScript and Lean.
- *The marks of coins stay for good,* 32 bytes and their row each. The price has to cover that (§9.2).
- *How old `root` may be:* as above for seats.
- *Contracts* see such money only once it has come out. Hidden amounts inside a contract are another step ([17-LAWS.md](17-LAWS.md) §12).
- *Whoever loses the lasting secret* gets no other one in this row. They begin as a new person.

**What went, and why nothing is missing** (one pass on 2026-12-23): days and an end for the purse, since the passes already bound it. A way back for anybody, since the owner has the key. A pass for each number and day in every purse, since one number is enough. Amounts of one digit on the way in, since the parts in one entry add up again anyway. A number of payments a day for the whole ledger, since each person's own costs the same. An address on a note, since `to` can begin with it. The lasting secret inside the coin, since the person's row already ties it.

### 10.2 A person that is only a name

*From `PROOFS_BY_DESIGN.md` §10. Design; nothing is built.* Somebody admitted once can act under a name that nobody can connect with them. **In the ledger a name is a person like any other,** with a first key of its own. What differs:

- **Taken off the list, a name loses what is scarce and never its money.** Elsewhere a name rests unless it proves each week that somebody admitted stands behind it. Here that proof is asked only for what is counted for each human: free payments, a vote, a validator's place. *Whoever pays the fee can pay, whatever has become of their admission.* Otherwise whoever keeps the list could freeze everybody's money by taking them off.
- **The free payments of a month** come from one proof, "allowance *j* of at most *F*", to the name that shows it.
  - *One allowance for a person and month, open and hidden together.* The person's row holds the share that is kept for open entries. It is set ahead and counts from the next month. The open counter gives only that share, and the hidden proof shows that *j* is within the rest, without saying whose it is. By default all of it is hidden.
  - *The month* is the ledger's, and the proof names it. *A refused payment uses its number up, an invalid proof doesn't.* So the ledger bounds how many proofs it checks for a connection.
  - *Owed:* how long such a proof takes on a phone.
- **All its keys lie in the names' own box:** first key, passkey key, code key and both secrets. Helpers can't bring them back, or together they could uncover the name. It names no helpers in its row either. **So whoever loses all devices and the code loses the money too,** and a client says that before the first payment to a name, together with the amount from which on it advises against.
- **How many devices it has shows in the row, and when they change.** *Proposed:* a name has one standing device whose main key all the person's devices can work out, and no daily key, since two devices would use its numbers twice. If two of them pay at the same moment with the same running number, one is refused for free and takes the next one. No limit for each device then, but the one for the day. After a removal the next step names a new key.
- **A name that votes or puts entries in order does so with a key of its own, on one device.** Two payments under one number are an accident, and one is refused. Two votes for one place are a lie and end that voter's say (tested by ae12), and two devices with one key would do that by themselves.
- **Whoever validates does so under a name that they use for nothing else** ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §5), since it shows each hour whether they are there.
- *Several names of one human* pay each other only in coins.

## 11. What replaces roles, offices and the rest

| Today | Where it is used | Afterwards |
|---|---|---|
| `roles` in the config, `ctxHasCap`, `tx.hasRole`, `caps` in the context | the contract `office`; tests | Nothing about the log's authority stands in the ledger. A contract asks for a path to the role instead (below) |
| `office`: "three of the current treasurers", whoever they are | the page's worker, tests, Namlu's plans for issuing | A `treasury`. Its members are persons, with weights and a threshold, and it changes them itself and keeps its address. **Or its members follow a role**, shown by a path (below) |
| An issuer who is a role | minting by several | `issuer` is the treasury's account |
| `checkable.holders` | Spec 07: home judges who held a role away | Gone. The rules of the other ledger name no roles, so home needs none |
| `revokedPrincipals` | the log's administrator takes a key out of use | The person removes the device (§4) |
| `authorityCutMs` in intent, config and statements | ties a transaction to a state of the log's authority | `rules` in the body, for module and config. For devices their row at the transaction's place |
| Capability bounds by the cut | a permission that ends when the authority changes | Its other time bounds, its period, or revoking it |
| `sources` | whose word counts in imports | Stays, once, in the config |
| Contract `person` | a shared account with devices and helpers | The person in the rules (§4) |

**Members who follow a role of a log.** A ledger holds *points* of other logs, and a transaction brings a path to a row under one. So a contract can ask for: "this person holds the role R in that log, under a point no older than T". A treasury can name such a role in place of members: then whoever holds it counts, with the threshold as before. The log can be the ledger's own, which is a log like any other here. The text on points, which the ecosystem session is writing, says how a point gets into a ledger, whose word it rests on and what a contract sees. This page needs of it that:

- the path stands in `transaction` and not in the evidence, so that the sender signs it, a step commits to it, and its bytes are counted;
- the row leads to the person's id in *this* ledger, since that is all a contract sees of a signer;
- nobody counts twice, whatever roles and paths are brought for them;
- the contract names T. **A role that was taken away still counts until the points from before are older than T.** Today it ends at once. A small T asks for a new point more often.

**An account for two.** A couple's account is a treasury with both as members and a threshold of 1. Paying through its contract needs `act`, which a phone may lack. So the treasury gives each of them a permission (`SpendCap`) for its account, without a limit. Using it needs only `pay`, no contract runs, and the daily key is enough. The limit of the phone still holds, since what is taken by a permission counts (§5). Only the treasury can give or take back such a permission, or change its members, and for that one of them signs with a device that may `act`.

**What nobody can do any more, on purpose:** the owner of a log can no longer keep somebody from their money. Whoever wants to be able to stop payments in an asset says so in the asset itself, where every holder sees it (§12).

**What a treasury with named members does differently from an office:** leaving a role does not end somebody's say. The members have to put them out. A client that shows roles and treasuries side by side points out who is in one and no longer in the other.

## 12. Freezing, chosen by each asset

### 12.1 Who may

A `ResourceDescriptor` gets the field **`freezer: null | { who: Id, freshMs: u64 }`**. It is set when the asset is defined and never changes, as nothing in a definition does. In a genesis `who` can be a name, such as `["account", i]`. `freshMs` is how old a proof that somebody isn't frozen may be (§12.2).

- **`null` means that nobody can ever freeze this asset**: not the issuer, not the log's owner, not the voters by an act in the ledger. A new program could, as it could do anything, and it is announced beforehand (Spec 12 §4).
- Otherwise the id in `who` may freeze and release accounts **in this asset only**. As a rule it is the account of a treasury, so that several people have to agree, and those can change while the id stays. If it is a person whose devices and helpers are all lost, what is frozen stays frozen.
- **The id of an asset says whether it can be frozen.** Today the id is a hash over log, domain, issuer and salt alone. Now the whole definition is in it (Spec 14 §3), the freezer included, and the last bit of the id tells the rest:

```text
h          = H("chronolog-ledger/resource/v2", log, framed(domain), CBOR(definition))
resourceId = h with the lowest bit of its last byte set to 1 if there is a freezer, and to 0 if there is none
```

  A definition is refused unless its id is this one (`resource:invalid_descriptor`), as today. So the bit cannot lie: an id with a wrong bit can never be defined, and nobody can hold any of it. In a genesis `freezer` may not be a `resource`, like `issuer`, and is filled in before the ids of the resources are made. `start` makes those ids by this same formula, and takes none from anybody.
- **A contract sees it too**, for any id it has: it is the lowest bit of the id's last byte. That reads no row and costs nothing in the size of a step. It works for assets the transaction does not name, and for those of other ledgers with these rules. It tells whether, not who: that is in the definition. And "no" means "if this asset exists, nobody can freeze it". It does not mean that the asset exists. For a stake that is enough, since nobody can pay in an asset that is not defined.
- **A client shows it with the asset**, before somebody takes it for the first time: "can be frozen by …". `ledger/read/1` has it in the definition.
- Freezing is all it allows. The freezer cannot take, move or burn what is frozen.

### 12.2 The acts

```text
freezes: [ { owner: Id, resourceId: Id, freeze: bool, reason: Id } ]        0 to 8, sorted, each account once
```

- **Freezing and releasing are acts of their own.** A body with `freezes` has only signers, references, statements, imports, redeemers, limits and ids beside it: no inputs, outputs, withdrawals, uses, mints, definitions, programs or act on a person (`freeze:mixed`). So a freeze never comes as a side effect.
- **Who agrees:** if the freezer is a person, they sign, with a device that may `grant`. If it is a contract, it is asked, and says yes to the list that its question shows. An `account` treats it like whatever its members decide: the threshold must agree, by signatures or by statements over the plan. There is no permission that hands this right on.
- `reason` is the hash of a text. The text says why, on what ground, and where to object. The ledger does not read it, and the freezer owes it to the person. In a private ledger, and wherever a guess at the reason would hurt somebody, the text begins with 32 random bytes.
- Freezing what is frozen already replaces time and reason. Releasing what is not frozen is refused (`freeze:not_frozen`). An asset without a freezer: `freeze:not_freezable`. Somebody else than the freezer: `freeze:not_allowed`.
- **A freeze stands in a topic of the asset, `freezes/<asset>`,** and never in the topic of whoever is frozen. There is a row for each frozen id, with `H("chronolog-ledger/freeze/v1", CBOR({ atMs, reason }))`, and releasing takes it out. *Why:* anybody can define an asset with themselves as its freezer. If freezes stood in the holder's topic, any stranger could take places there again and again, and hold up the payments of somebody who holds none of that asset.
- Somebody can be frozen before they have anything.
- **Whoever gives away something of an asset that can be frozen shows that its holder isn't:** the path to that place in `freezes/<asset>`, under a state of that topic that its members have signed. No row there means not frozen. The asset's id says whether this is needed (§12.1), so a payment in ku or any other asset without a freezer brings nothing.
- **How old that state may be is in the asset's definition (`freshMs`).** It can't be a setting of the payer's topic, or somebody frozen would set it to a year.
- *What it costs:* such payments are larger by a path. A freeze holds for everything dated more than `freshMs` after it, and before that for whoever shows a newer state.
- **A fresh signature is given when somebody asks for it.** The payer's device asks the members of `freezes/<asset>` for their word on the last closing (Spec 10 §3), which is the same root again if nothing has changed. So a quiet asset costs nothing, and a device asks ahead for what it pays with often. Only if so many of those members are away that no quorum is left can nobody pay in that asset.
- Where nobody votes, every device has that topic and looks at the row itself, at the payment's place in the order.
- Every act is in the log with its reason's hash. In a public ledger everybody can count them.

### 12.3 What a frozen holder can still do

**One rule: in no transaction may what a frozen holder has of this asset become less** (`asset:frozen`). For units that are not interchangeable: each unit they had is still theirs after it.

**Who holds what.** Whoever's id a balance or a row lies under, a person's or a contract's. To stop a contract one freezes its id.

The rule compares, for each frozen holder and asset, all that is theirs before the transaction and after it: the balance and the rows they laid together. *A row that is bound is the exception* ([Spec 17 §2](17-LAWS.md)): its owner gave it out of their hands before, so whoever it was meant for may still take it.

| | While frozen in asset A |
|---|---|
| Receive A | Yes, from anybody, also a refund or what a contract owes them. It stays there |
| Send or burn A | No, on balance. If they pay 10 and get 10 from somebody else in the same transaction, they have no less. That gives nobody a way out: the money that moved on is the other person's |
| Lay A in a row, or take a row of theirs back | Laying no, or yes only if nobody else may take it. Taking back yes |
| Someone uses a permission on their money | No. The money is the frozen holder's. The permission stays and works again after the release. Its periods go on |
| They use a permission on somebody else's money | Yes. That is not their money. The freezer can freeze that account too |
| Put A into a contract | No |
| A contract that holds A since before | Goes on. The money is the contract's until it pays. It can be paid to others, also with the frozen person's signature. Who wants to stop that freezes the contract |
| Pay a fee in A | No, or a freeze would leak through the account that fees go to. `pay` refuses, for free. **Somebody else can pay it** (§6.3), so the person can still change their devices, sign, and use other assets |
| Everything else: other assets, devices, helpers, signing | Yes |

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

**Ku has no freezer** (`freezer: null`). So nobody can ever freeze it, and its id says so. Since `freezer` can't be added later, changing that would mean a new asset and an exchange of the old one.

## 13. Each ability of what is deleted

| Ability today | Afterwards |
|---|---|
| **`person`: pay from any device** (`usePerson`, `payAll`) | An ordinary payment. No contract runs |
| Hold money, objects and permissions in the shared account | They belong to the person's id |
| Give and revoke allowances; they outlive the device that gave them | The same, with the right `grant`. The grantor is the person |
| A device adds another device | A card device at once, out of its own limits. A standing one by a step: two keys at once, one key after the wait |
| A device may use the account in other contracts (`empower`) | The right `act`, for each device |
| Propose, stop, replace, finish a change | `ask`, `stop`, `step`. One waits for each key, and none replaces another. **Stopping takes a device and a key**, and no longer any device alone |
| A device and the helpers change things at once (`changeNow`) | The helpers and the passkey, or the helpers and more than half of the devices |
| Helpers alone, with the waiting time | The same. They count as the code |
| Anybody can finish | The same |
| No recovery at all | No proofs and no helpers. More than half of the devices is then the only key, and every step waits |
| Helpers approve from elsewhere, before it is known who else will (`approve`) | They sign the act, and somebody gathers the yeses (§4.2). It is good until the next step |
| One change device removes a pay-only phone at once | Card devices as before. A standing one is switched off at once, which stops the money, and leaves the list by a step |
| A device without the right to change | A card device |
| A device without a limit, chosen by any change device | By both proofs at once, or after the wait (§4.5) |
| Several persons as "devices" of one account (a couple's account) | A treasury with a threshold of 1, which gives each of them a permission without a limit. So both pay from a phone that has only `pay` (§11) |
| Look up a person's devices and what waits (`readPerson`) | `ledger/read/1`: `person`, `device` |
| An account at an address of its own, apart from any key (`accountOf`) | The person's id, which is a key's hash. An address that nobody's key made is an object's account, as before |
| **`office`: members follow the log's role** | A treasury that names the role, and a path to it under a recent point (§11). What changes: a role that was taken away counts until T is over |
| Nobody counts twice; a threshold from 1 to 16 | The same in a treasury |
| An office pays, mints, gives permissions, holds objects | The same in a treasury |
| **`tx.hasRole` in contracts of one's own** | The contract asks for the same path, for any log and not only its own, or names persons |
| **Taking a key out of use in the whole ledger** | **Gone for others, on purpose.** For one's own device: `remove`. For money in one asset: a freeze, if the asset allows it (§12) |
| A transaction that is void after a change of authority | `person:not_a_device` after a change of the device. After a change of module or config only what was signed for those rules alone (`intent:other_rules`) |
| Statement made under an authority from the future (`statement:future_authority`) | Gone. No statement names an authority |
| **A statement counts though its signer's key was put out later** | It counts by the devices at the place where it is **used**. A removed device's statements are void from then on, also the honest ones, and are signed again |
| Home judging roles of the other ledger | Not needed |
| Read a page's session: which key is it, and for whom | `ledger/rows/1` files devices under the labels `person` and `key` |
| One signature by two or more kinds of envelope | One signature by the sender. The others sign the body |

**What `ledger/read/1` gains:** `person` (the row, by id), `device` (the row, by person and main key), and in `limits` the price and what is free. `balance` answers `{ amount, freeze }` with the freeze's digest from `freezes/<asset>` or `null`; its time and reason come from the entry that made it. `once` answers whether there is a mark at a person for an id, and for which transaction. **`ledger/rows/1` gains** the rows of persons, filed under `owner` and under `helper` for each helper, so that somebody finds the people they help. Rows of devices are filed under `person` and `key`.

## 14. Refusals

Free means: nothing is written and nothing charged, in `pay` or in a plain payment (§6.6), which gives the codes of `pay` too. A form error is refused by `admit` before that. "Act" is what is judged by §4.

| Code | When | Stage |
|---|---|---|
| `person:malformed` | a card or an act breaks a limit or rule of §2 or §4.2 | form |
| `person:not_a_device` | no such device now: another card, a removed device, a first key that was replaced | pay for the sender, else two |
| `person:not_allowed` | the device lacks a right, or a daily key was used where the main key is needed | the same |
| `person:number` | the running number is not above the last one, more than 1,024 above it, or outside the card's 1,024 for a daily key | pay |
| `person:over_limit` | over the day's limit, or an asset the card does not name | pay for the fee, else two |
| `person:not_agreed` | the keys behind the yeses are not enough for this act | act |
| `person:unknown_device` | an act names a key that never was a device of the person | act |
| `person:key_used` | a new device has a main key that is or was a device of the person | act |
| `person:bad_renewal` | the new card breaks a rule of §4.6: its start, its daily key, a limit that rises, another right | act |
| `person:too_many` | more than 16 devices | act |
| `person:nothing_to_do` | the act would change nothing | act |
| `person:nobody_left` | no standing device would be left | act |
| `person:nothing_waits` | a `stop`, or a `step` without enough yeses, and nothing waits for it | act |
| `person:other_step` | `after` is neither the last step nor one that these keys can go back to | act |
| `person:waits_already` | an `ask` while another waits under the same key, or not later than the last one | act |
| `person:full` | a step by weaker keys while all places in `former` are taken | act |
| `person:raises_limits` | a step at once without both proofs, or any step while a place in `former` is taken, that lets more be spent in a day or shortens the wait; or a card beyond its device's own | act |
| `person:too_soon` | a `step` by one key before its wait is over | act |
| `person:off` | a device that is switched off pays, lays, grants or acts | pay for the sender, else two |
| `once:ended` | the end in `once.id` is over, or more than 32 days ahead | pay |
| `once:used` | there is a mark for `once.id` | two, in a plain payment free |
| `once:not_signed` | `once.at` is neither a person who signed nor a contract whose answer takes the id | two |
| `intent:other_rules` | it names the only rules it is good under, and others are in force | form |
| `intent:wrong_domain` | another log or domain | form |
| `topic:not_named` | the transaction needs a topic it does not name (Spec 14 §3) | two |
| `finding:not_checkable` | evidence on a checkable ledger | pay |
| `payment:malformed` | a plain payment whose form is wrong (§6.6, row 1) | form |
| `payment:other_fee` | a plain payment that costs a fee, in another asset than the fee's | free |
| `resource:too_many` | more of an asset would circulate than 2^128 − 1 | two |
| `asset:frozen` | a frozen holder would have less of the asset | pay for the fee, else two |
| `freeze:mixed` | a body with `freezes` does something else too | form |
| `freeze:not_freezable` | the asset has no freezer | two |
| `freeze:not_allowed` | neither the freezer's signature nor their contract | two |
| `freeze:not_frozen` | a release of what is not frozen | two |
| `fee:not_paid` | whoever has to pay has too little | pay for the sender, else two |
| `fee:not_agreed` | a plain payment would cost the fee and says that it may not | free |
| `fee:not_signed` | the body names a payer who did not sign | two |
| `auth:invalid_signature` | the sender's: no valid entry. Another's: stage two | |

**Gone:** `auth:revoked`, `auth:unknown_principal`, `auth:authority_cut_mismatch`, `statement:future_authority`, `capability:stale_authority`, `intent:command_id_conflict`, `intent:duplicate_already_committed`, and the kit's 1321–1323 and 1331–1335.

## 15. Before it ships

**Attacks.** Each is a test through the whole ledger, and a vector for Rust and Lean where one transaction decides it.

1. **A stolen device that may only pay.** It pays up to its limit and no more: over midnight, with two assets, by refused transactions with a price, with a permission the person holds, through an own object, by signing in a transaction that somebody else enters, with somebody else's money coming back to the person in the same transaction. **It renews ten times in a day**, with the assets of its limits swapped, with one left out and named again later, with a higher limit, with the same daily key. It tries to give away an object with data, to use up the ids of coming bills, to add a device, give a permission, sign beside a contract, sign a statement. One change device removes it at once. With no change device left, the helpers do, and it cannot stop that.
2. **A stolen standing device,** as one of three, one of two, and the only one; alone, with the passkey, with the code. It switches the others off, and is switched off by one of those. It adds a card beyond its own limit, a second one, and one it never enters: refused. It tries to raise a limit by a step, by a card, by going out and coming in anew, and by a standing order it leaves behind. After each: spent in a day is at most what all devices could before. It empties the account, and the owner still gets it off the list.
   **Two keys against both proofs:** the thief makes one, two and three steps; the owner goes back on the last day of the wait, and a day too late. **Their first step names proofs of their own,** and the next one tries to raise the limits or shorten the wait: refused. An ask dated a thousand years ahead: refused.
3. **A stolen helper**, alone and up to the threshold, with the passkey and with the paper code: the paper and the helpers are one key. One helper tries to count twice, by a second device or by a second place: counted once. A replaced helper signs: counts for nothing.
4. **What a removed device sends:** a payment, a statement, a yes, an ask, a renewal, a seat, as the sender and as another signer, and what it signed before. All refused. The same entry with its place before the removal stands. Its main key is added again: refused. It renews at the same moment as it is removed, in both orders: it is out. **What waits** is over after any step. An old `ask`, `stop`, `off` or `step` is entered again by a stranger, after a stop, after a step, and after the device was switched on again: refused, and free.
5. **A replay**: on another ledger, in another domain, after a change of config, by another sender, for another person who has the same main key and the same daily key in a card, and the same entry twice.
6. **The first key**: after its removal it pays, changes and opens; all refused, also after `adopt` and with a witness that hides the row, which is `missing`. The same when the first change gives it a card, and when the first change is its very first entry.
7. **A carrier spoils an entry**: changes evidence, an import, another's signature, the list of topics, the order. Each gives another id, which the sender has not signed.
8. **Somebody takes a body others signed** and enters it with a broken proof. They are charged, there is no mark for its `once`, and none of the others pays anything. Two signers enter the same body: it happens once, and the second pays for the refusal.
9. **Somebody else's money**: a sender who did not sign, a payer named in the body who did not sign or has too little, one whose place in `signatures` was swapped with another's.
10. **A flood**: random bytes, right form with a wrong signature, right signature by a key that is no device, a sender without money, many entries of a sender who can pay for one, free acts that are refused, by a standing device and by a card device, and one act with a thousand dates, while the owner switches that device off with another one. How much work each costs a member is measured, and that none gets past a neighbour.
11. **A name without a signature.** A body names a stranger who never signed: as `once.at`, as `payer`, as an owner. All refused, and the stranger's id is free. The same with a contract as `once.at` that somebody runs for a trifle: refused, and the id of the bill it is to pay is free. Three of five helpers sign, then another three, for the same step: it happens once. Signatures are taken out until one too few is left. All helpers' signatures are taken out of a change that one device could have made alone: refused.
12. **Getting round a freeze**: by a permission, an own object, a burn, a contract, a fee, a payment to oneself, an object with two assets, an incoming payment in the same transaction. By a frozen object that hands itself to a person, with its id kept. By a definition whose id has the wrong bit, or names another freezer than the id was made with. By a freezer of another asset, by the issuer, by a treasury short of one vote. By somebody frozen at 0 who is then paid. Freeze and payment close together, in both orders.
13. **A freeze and a vault**: the vault, somebody who asks and somebody who leaves are frozen at home, while a false post is struck and a true one stands. A vault whose stake can be frozen cannot be opened; an exit away is requested and then frozen, with a price and without; a vault closes over a frozen balance and pays it once.
14. **A plain payment**: each byte of payment and card changed; read as the general form and the other way round; repeated, repeated with the same number and other content, repeated from another device in the general form with the same `once`; over the limit by the fee alone; in an asset other than the fee's; with the largest fee and amount; where `to` is the payer or the payee; one that may cost no fee when nothing is free any more; with every two rows of §6.6 wrong at once, for the code; on another ledger, and after a change of the price.
15. **The same thing twice**: the same bill from two devices at the same moment, and from a new device after all others were lost. The same bill from two devices that click a day apart, with an end and for good; and once more after the end, with the first payment in the history. **Paying again after the end**: at once with the same number, with the old try coming in first, second and after a change of orderer that gives up either; after a later entry has counted; from another device, before and after the wait; a fifth time.
16. **The running number**: a jump to the largest; one more than 1,024 above; renewing after the last number of a card; 1,024 free refusals in a row, then `renew` and a payment that counts, then one of the refused ones again; a late entry with a lower number; an entry dated a year ahead and the one that replaces it, also as a renewal and as the first entry of a card.
17. **A change of orderer gives up batches** (Spec 09 §4) in which a device was renewed, removed or added, a payment was refused or charged, or a mark was forgotten. All are entered again in their old order, and in another one. Nothing is paid twice, no daily number is used for two entries that count, and a removal holds also when a later entry of the same device got in first.

**Runs.**

- Two devices ask, stop, switch off and make steps in every order; the person who results is the same in every implementation, and the same as by Chronolog's rule and its vectors.
- A random run against a simple model of §4 and §5, with this checked after every step: every person has a standing device, the number of a device only rises, no person's row and no mark is lost, no standing device came or went without two keys or the wait, and nobody spent more in a day than the limits before the last step by both proofs allow.
- With a price, any transition cut into `pay` and the rest gives the same root as the whole. With `null`, a refusal leaves the root.
- A plain payment and the same one in the general form leave the same balances, but for the fee, the same device's row and the same mark.
- Prices that come and go, and ledgers taken over by another program and back: nothing is charged twice.
- The greatest row of each kind and one a byte larger; the largest act; the size of each step in §9.1. No row is read that was not counted.
- The vaults of Spec 07 against a ledger with a price: a charged refusal left out of a post, a `Refused` for one that should have been charged, a request that runs out too early, one whose device signs something else meanwhile. The signers are silent for `closeMs` and then post a state from after a request ran out.
- A device pays the fee for its own removal, and for its own renewal, with a price and without: its old row does not come back.

**In Lean:**

1. A device without `act` and with limits costs at most its limits for each UTC day, fees included, whoever enters what it signs and however often it renews. No act it signs changes the list of keys, except that it may renew itself (`person_acts` and `person_stays` of today, carried over and added to).
2. A standing device comes or goes only by two keys, or by one whose wait is over. **What all devices together can spend in a day never rises but by both proofs or the wait, and never while a step can still be gone back over,** whatever steps, cards and renewals come in between. Whoever switches a device off, no order of switching lets it pay again before the next step.
3. Once a person has a row there always is one, and the first key does nothing beyond its card. A main key that was removed never counts again for this person. Adopting keeps both.
4. Money leaves an account only by a device of its owner, a permission, a contract that owns it, or a fee its owner signed. Conservation holds with fees. What a frozen holder has of the asset, in their account and in all live objects they hold, never becomes less, a fee included. An asset whose id says that it cannot be frozen is never frozen for anybody.
5. An entry is charged at most once, only its sender or a payer who signed the body pays, and exactly what its bytes cost under the rules it names.
6. A refusal in stage two leaves exactly what `pay` left; with a price of 0, the state as it was.
7. An entry counts at most once, and for no other person than the one in its card. No two entries of one device that count have the same running number, and so none use the same daily number of a card.
8. While a mark stays, no request happens twice under any of its ids, and only somebody who signed, or a contract that ran, has the mark. No try is accepted once a mark for it may be gone.
9. Whoever counts as a signer has signed exactly this body, in one of the two ways of §6.3.
10. Every person's row always has a standing device. A list that can be gone back to stays so until its time is over, whatever others enter.
11. `renew` never gives more for the day than was left.
12. What the finding `Refused` finds, `pay` refuses. For an entry that touches only the sender's own balances and own objects, nothing that others do makes `pay` refuse it, but for time, a change of rules, a freeze, and whoever has a permission or a device of the sender's. A later entry of the same device can.
13. The size rule of Spec 07 §7.2 with the rows of §2.
14. A plain payment and the general form of the same payment, with the daily key, leave the same balances, device's row and mark. (The fee differs with the count.) No bytes can be read in both forms.

Assumed, and named in the statements: no collisions in BLAKE3 for the tree and the cards, none in SHA-256, and that a person's id never equals a card's hash.

## 16. What has to change in the other pages

What Specs 14 and 15 change in the other pages stands there (Spec 14 §8, Spec 15 §6). From this page comes:

**Spec 03**
- §1: owners, holders, grantors and issuers are persons. The capability's bounds by the cut go. The use of a permission counts toward the device's limit. `ResourceDescriptor` gets `freezer`, `ResourceId` its new formula (§12.1; also in Spec 00 §2.2), `AccountRecord` becomes the row of §2.3.
- §2.1: `IntentBody`, `StatementCore`, `TransitionIntent` as in §6 here. The keys beside the intent go.
- §2.2: `pay` before the six stages; stage 2 of the kernel reads devices instead of keys; prices of §9.2; the codes of §14. The sentence that a refusal leaves the state as it was holds only without a price.
- Stage 3 and 4: `freezes`, the target `Freeze`, and that a frozen holder has no less afterwards.
- T1 and the theorems on authorization: with fees, and with devices.

**Spec 04:** the question gets `freezes`, and for each asset it names whether it can be frozen. `signers` has the persons who signed.

**Spec 05**
- §1: the rows of §2 here. A resource in a genesis has a `freezer`, whose names are filled in before the resources get their ids.
- §5: `price` in the config; the payload of §6.3, and the plain payment of §6.6 as a second form of `transaction`; the new questions and labels of §13. "An intent names the hash of module and config" gets the formula.

**Spec 07**
- §3: `Refused` means "`pay` refuses it"; `Carried` tells `untilMs` and takes no plain payment. The rule for requests in §5 gets the time limit of §8.6, and that the asking device signs nothing more until the answer.
- "Fact id, author" becomes the entry's id. There is no author.
- "A step is an accepted transaction" becomes: a transaction that was accepted or charged.
- §7.2: the kinds of rows of §9.1. The places in `freezes/<asset>` of those whose rows are taken from are rows of the second kind.
- §5: what a freezer does to a request, and to whom one trusts with a vault (§12.4 here). The terms of a vault get `stake`, and `posts.ts` takes `bond` and `fee` in it. The contract refuses a `stake` that can be frozen. The order of refusal in §7.2 gets the holders' balances, with the other rows that follow from an object. Attacks 2 and 22 fall away with the roles.

**Spec 08:** the payment's words become those of Spec 14 §4. The key root is in the device's card and no longer in the account.

**Spec 09 and 10:** the entry without a carrier; what can be demanded (§8.4); turns go by `by`.

**Spec 11**
- §2: the message `admit`; `fact.author` only where there is a carrier; the interface `ledger/admit/1`.
- §5: "An open ledger needs a price" points here.
- A device needs BLAKE3 to make a card. TypeScript has none in the ledger today, so it comes from the module or a small WebAssembly file.
- The runtime: the refusal `PRICE_NEEDS_CLOSING` and the warning `LEDGER_WITHOUT_CLOSING`.

**Spec 12**
- §5: persons, devices with their marks, and freezes belong to what must never be lost.
- §6: `rules` as named here.
- §4: the sentence on a device that may only pay is §4.8 here.

**NATIVE.md:** rows 7 and 8 point here.

**Code that goes:** nothing more. The `person` and `office` contracts went when contracts became programs. Namlu's money commands take an id made as in §10.

## 17. Decided here

1. **A sender who is not a required signer.** If they had to be, a shop that pays a fee would count as a yes in every contract that asks for it. Anybody may carry and pay, and only signers sign.
2. **One rule for accounts and ledgers** (2026-12-23), in Chronolog, and this page only gives it keys, dates and helpers. The ledger's list is still its own, with keys of its own: a common list would show in every ledger that it is one person, and a ledger would go by a service's word for the days.
3. **The device's card outside the state.** The daily key alone takes 32 bytes, since a FORS root needs its 16 bytes `p`, and the person 32 more. So the row has the card's hash, and the card comes with the signature.
4. **The rights stand in the card**, since the row has no room beside number, day and amounts, and the card is at hand wherever they are needed.
5. **At most two limits, each below 2^96.** That is what the row has room for: the asset people pay with, and the one fees are paid in.
6. **A running number instead of the date of the last entry.** With a date, one entry dated far ahead would lock the device out (Spec 15 §2). It also takes the place of a number for the daily key, a mark for each number used, a number for each renewal, and the list of charges.
7. **Acts on a person stand outside the running numbers,** and those that take away are always free (§4.7). Nothing may get in the way of locking out a stolen phone, neither a later entry of it nor an empty account.
8. **A device is named by its main key.** A card's hash changes with each renewal, and a counted number can move when an entry comes late or batches are given up after a change of orderer.
9. **A co-signer uses the main key.** Only the sender's number is counted, so a daily key could otherwise use one number twice.
10. **What waits is a hash.** Kept in full it would be several KB for each key, and every step that reads the person would have to count it.
11. **An act has a form of its own.** No question of what comes first, no payment hidden behind a change, and a name among the signers always means a signature.
12. **What is given or laid counts toward the limit** (§5). Before, a device with a limit could give no permission at all, and add only devices that spend nothing.
13. **`act` wherever a contract runs.** The rules cannot know what a contract makes of a signature.
14. **What comes back is taken to be the others' money first** (§5). A limit that counts too much is a nuisance, and one that counts too little is none.
15. **The id of a named request is a plain hash of its name** (2026-12-23). With a secret in it, a device had to list the ids under older secrets, a new secret had rules of its own, and whoever lost all devices could pay a bill twice. What is given up for it stands in §10.
16. **The entry holds the evidence's hash,** so the sender signs the evidence and a step still commits to `transaction` alone.
17. **Only the sender's signature makes an entry valid.** The others are checked at the sender's cost.
18. **A day in UTC.**
19. **What has waited is carried out by anybody.** Its content is agreed already.
20. **One rule for a freeze: the holder has no less afterwards.** A list of forbidden ways would miss one.
21. **The holder of an object is asked anew after the transaction** (§12.3). Following the object's id whoever owns it would do as well, but would cost a second row for each asset in each own object.
22. **The bit stands in the asset's id** and not in the context (§12.1). In the context it would need the definition's row, and would say nothing of an asset the transaction does not name. As it is, it is a look at one byte in Rust and in Lean, and a proof opens nothing for it. It costs one bit of the hash.
23. **A freeze stands in a topic of the asset, as a digest.** In the holder's own topic any stranger could hold up their payments with it (§12.2). A payment needs only "frozen or not". Time and reason are in the entry that froze it.
24. **A step ends all that waits,** since it was made for the old list.
    **The sum of the limits instead of the limits of before** (§4.5). a1d003's search has "the limits from before go on until the wait is over". The sum says it without a time in the state, and holds for card devices too. *Not searched in this form.*
25. **A freeze ends for a vault with the other ledger.** Otherwise the money would be stuck for good, with nobody left who could release it.
26. **A plain payment has one stage.** All that can go wrong with it is as cheap to find out as what `pay` checks anyway. So there is nothing to charge for.
27. **Its fee has to be in its own asset.** A second balance of the payer's would make every proof longer for a case that the general form covers.

## 18. Open

- Chronolog's account group has to follow the account's list of devices, and the devices have to carry each removal into every ledger (§10). That is a piece of work of its own, on the client's side.
- **Two of three keys on one phone** is the weak point that no rule closes: the only device, unlocked, with its passkey. The limit bounds the loss, and the code gets the rest back within the wait.
- *Settled by the search* (a1d003, 420 worlds): a new ask under the same key is refused and doesn't take the older one's place. Otherwise an owner whose passkey has been copied could be held up for ever. *Searched* (a1d003): with both rules on what was spent today (§4.4, §4.5), never more than the sum of the limits goes out in a day: up to 3 devices and 6 moves, one asset, one going back. Two assets with `renew` hold as well, standing orders over 4 days with up to 4 at once, and permissions and how they are taken over. *Not searched:* devices without a limit, `daily`, and permissions that are passed on.
- **The bytes of a step (§9.1)** wait for the paths of the new tree. Until they are there, nobody should rely on the largest cases fitting into 524,288 bytes: the person's row alone grew from 1,367 to 2,913 bytes.
- **Starting values**, to be set anew once something is measured: 16 refused free acts a key and day (§8.4), 3,000 units for a mark that is for good and the other units of §9.2, renewing 768 numbers after the start (§4.6), 7 days for the wait.
- What a plain payment costs to prove with its device, limit, fee and `once` has to be measured with the prototypes (`PROOFS_BY_DESIGN.md` §8).
