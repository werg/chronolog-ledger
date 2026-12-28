# People: who somebody is, what happens once, hidden payments, and freezing

Status: **built** are §1, §2 and freezing (§6). **Not built** are hidden payments and names that nobody can connect with a person (§3 to §5): a design, and no ledger offers them.

## 1. Who somebody is

**The kernel knows accounts, of keys and of programs, and no persons.** Whoever has several devices, or decides together with others, has an `account`: a contract like any other ([Spec 04 §7](04-PROGRAMS.md)), whose id stays while its members change. What a device or a helper may do, the account says; who may write to the log at all, the log says.

| What a person needs | Where it is |
|---|---|
| Pay from any device, hold money and rights in common | `account`: its members do anything in its name, and a member can be a key, another account, or whoever holds a unit of an asset |
| A phone that may spend only so much a day | a right of the account: to whom, how much in all, at once and in a period |
| Add, remove or replace a device; helpers who bring somebody back | a change of the members by the threshold, at once or after a time in which it can be stopped |
| An office or a treasury: "three of these five" | the same, with weights and a threshold |
| An account for two | the same, with a threshold of 1 |
| Statements and approvals made elsewhere | members approve one plan beforehand, or leave their word at the account |
| Take somebody's key out of use in the whole ledger | *Gone, on purpose.* The owner of a log can't keep anybody from their money. Whoever wants to be able to stop payments in an asset says so in the asset, where every holder sees it (§6) |
| Running numbers and daily keys of devices | *Not needed:* an entry in the log counts once, and so does a `once` ([Spec 15 §2](15-ONE-WAY-FOR-EACH-THING.md)) |
| Members who follow a role of a log | *Not built.* An account could take "whoever holds the role R in that log, by a state no older than T" in place of a member. The path to the role stands in what is signed, nobody counts twice, and a role that was taken away counts until T is over |

## 2. Doing things once

A request that is made twice must happen once: a click repeated, or the same bill paid from the phone and from the window. `once` sees to that if both have the same id (Spec 14 §3). So the id follows from the name of the thing, in every ledger alike:

```text
once.id = end ‖ the first 28 bytes of the id that Chronolog gives the request: the hash of log, person, name and end
```

The person is in it, so two names of one human who pay the same bill don't show the same id.

**Nothing secret is in it.** So every device of a person comes to the same id, also a new one after all others were lost. *What that costs:* whoever may read the ledger can test whether somebody's request had a certain name. They see who paid whom and how much anyway. **Where the name would tell more than that, whoever writes the bill puts 16 random bytes into it**, and all the payer's devices get them with the bill. The kit does so unless an app says otherwise. Whoever cannot read the ledger learns nothing, since every transaction has a salt and what they may be shown rests on that.

The name is the app's: at most 1,024 bytes that name the thing wanted. `end` is 4 bytes, in minutes (Spec 14 §3).

- **The end belongs to the thing and not to the try**, such as the day until which a bill can be paid. So every device comes to the same id. An end counted from the click would give the phone and the laptop two ids, and the bill could be paid twice.
- **If the thing has an end within 32 days, that is the one**, and the mark goes with it. The app has to name it, or say that there is none.
- **For good (`ff ff ff ff`) only if the app asks for it**, because the thing has no end or a later one. Such a mark is a row that stays.
- **After the end, the id protects no more.** An app that still wants the bill paid first looks in the person's history whether it was. Only then does it give the thing a new end. The kit sees to it that the old try can't go through as well ("Paying again" below).
- For a request that no other device ever has to repeat, `once.id` is an end of the kit's own and 28 random bytes.

**A request is repeated with the same `once.at` too**, which is the person as a rule. The mark lies there and nowhere else.

**Paying again after the end.** A new `once` is a new payment, so the kit waits until the old one can't come in any more:

- With one orderer or a committee, until this device has held a batch dated after the old end for as long as the app wants, by its own clock. That is an hour by default, as for anything that pays out by itself ([Spec 09 §4](09-LEAST-WORK.md)). If the ledger changes its orderer later than that, the old try could still come in, and both would be paid. After the ledger's waiting time, 7 days by default, no device goes back that far by itself.
- Where members make entries final, only until the refusal is final. Nobody orders there, so no change of orderer gives anything up. If more members lie or are lost than the ledger reckons with, the old try could come back, as any final payment could then go.

**"There is a mark" does not yet mean "it was paid".** A stolen device signs as the same person, and can use up the id of a coming bill with a tiny payment. So before a client says "paid", it looks at the transaction that the mark names by its id, and compares what it did with what was wanted. If it is another one, the client says so and takes a new name. *A mark therefore holds the id of its transaction* (`paidBy` in the kit).

## 3. The person's secrets

*Design; not built.* What is called the person's row here is a row of their `account`.

*Payments that hide who pays* need more: with a plain hash, whoever knows a person and guesses a name could see from the mark that they paid. There the mark has to come out of the proof, made with the person's secret (Chronolog's `PROOFS_BY_DESIGN.md` §3.2). Their form is designed in §4, and nothing of it is built. **Owner:** the ledger session for the payment's form, its marks and what a person sees; whoever writes `PROOFS_BY_DESIGN.md` for the proof. **Neither they nor a hidden "balance at least so much" for assets that can be frozen:** a payment in one shows that its holder isn't frozen, and that names the holder (§6.2). **Condition:** no ledger offers them before the points below are solved and tested with real proofs, also after a device was removed and after all were lost. Until then the payment screen says that everybody who can read the ledger sees who pays. What is known of them:

- *Their marks lie apart,* in a map that only an entry with a valid proof can write to. In the payer's topic a mark would name the payer. And nobody can check that a plain `once.id` is the hash of a name: in a shared map, whoever sees a hidden payment on its way could use up its mark with a payment of their own.
- *They need a form of their own,* since whoever signs an entry gives the payer away.
- *The same bill after a change of secret.* A mark that comes out of a proof is made from a secret of the person, and the current one changes when a device is removed. Then the same bill would get a new mark and could be paid twice. **So a person has two secrets for each log: one that changes when a device is removed, and one that stays.** Each has a digest of its own in the person's row. The one for the secret that stays is written once and never changed, so nobody can take another one to be counted twice. The mark is made from the one that stays. *As far as it is:* the proof exists. It shows that somebody in that list has a certain right, and which mark their lasting secret gives. **It says nothing about a payment:** neither the amount nor that the payer has it. It has passed its writer's forgery tests: 1,438,772 changed cells over six tables, none accepted that shouldn't be, 360 of them tried as real proofs too. For up to 1,024 people it has 330 KB and takes 184 ms, one step more than an ordinary right. That was measured natively on a busy server; in a browser this one has not been measured, and no proof on a phone. **Nobody outside has reviewed it, so nothing may rely on it yet.** It keeps people from paying twice by mistake. (Measured with both secrets in one digest, before this was decided on 2026-12-23.)
- *Open: a removed device* still has the secret that stays. Under a state from after its removal it can no longer prove anything (under an older one it can, for as long as somebody still takes that state). And it can test whether the person paid something whose name it guesses.
- *Open: all devices lost, and Home not recoverable.* Then the secret that stays is gone, and nothing recognises the old marks. So hidden payments are only offered where that secret is sealed to the person's group in Home, and a client says before the first one: "If you lose all your devices and can't recover your Home, this ledger will no longer recognise bills you have already paid. You could then pay one twice." This only guards a person against their own mistake, so nobody else may rely on it.
- *The end can be read,* so it has to be one of a few set times.

**The person's secrets** prove who somebody is without giving a name (`PROOFS_BY_DESIGN.md` §3.2). Only what is hidden needs them (§4, §5). They are two times 32 random bytes for each person and log: one that changes when a device is removed, and one that stays. They are never derived from a device's key, or they would go with the device. **Which one is current stands in one place, `seat` in the person's row, and the lasting one beside it.** The rules never see a secret.

**The list that hidden proofs rest on is worked out from these rows,** and no entry writes to it. It has one seat for each person of this ledger, with this ledger's keys. Chronolog's `seats` has one for each account, which a public ledger never names; the code that makes a seat is the same (`seat.rs`).

- **It says "somebody of this ledger" and never "one human".** Where people act under names, each name is a person here, so one human has several seats. Whatever is scarce, such as a vote or a validator's place, is counted by a mark that comes from the list of those who admit people ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §1).
- *When:* with each batch, or each closing where members vote. Its root is signed with the rest. So no payment waits for a seat. Whoever is new pays by name at once, and hidden once the next root is signed.
- *Numbers go by the order of the entries,* by date and then id where there are no batches, and never by where somebody closes. Otherwise two devices that close at different points would have two lists for the same entries. No number is ever given to somebody else.
- *Only a ledger that offers something hidden* keeps such a list.
- *Open: how old the state under a proof may be.* That long, and until the next root, a removed phone can go on paying hidden. It has to be a fixed short time, longer than a slow phone takes for a proof (not measured). "Not older than the last time a seat was emptied" would let anybody void all others' proofs by removing a device of their own.

**How a device gets it.** Chronolog's group of the account seals content to all devices of a person. The person's secrets are kept there, all of them in order. A device that is added is taken into that group and gets everything in it. Nobody else does, no helper and no administrator. *The ledger needs of Chronolog that this group follows the person's list of devices: it takes in who is added and puts out who is removed.*

**When a device is removed, its proofs have to end too.** The entry that removes a device, or switches it off, also empties `seat`, until one of the devices that stay writes a new commitment, unasked. `lasting` stays. A device that is switched off can't. The removed device keeps the old secret and can prove nothing under a later state. Helpers who recover a person cannot make a secret for them, and the first new device does.

**"I lost this phone" is one act for the person.** It is a step in their account. Their other devices then do the same in every ledger, each with the keys of that ledger. Which key is which device there stands in the person's own private log, and Home shows where it isn't done yet.

- *Switched off at once* everywhere, by any device, without waiting for the account.
- *With one key,* the device asks in the account and in all ledgers on the same day, and carries the step out in a ledger only once it is in force in the account. Otherwise the wait would come twice.
- *What it can't hide:* ten removals within a minute let somebody who watches all ten ledgers guess that it's one person.

## 4. A payment that hides who pays whom, and how much

> Where [28 §6](28-WHAT-IS-LEFT-TO-BUILD.md) differs, it holds: hidden payments are a contract, proofs are not combined, and there is no fee.

*Design of 2026-12-23, attacked and sized by aba5 (`PROOFS_BY_DESIGN.md` §10.6). A trial circuit is measured, nothing else is built, and no ledger offers it (condition in §3).* Names that nobody can connect with a person are worth little while the money between them can be seen.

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
Ready = { log, domain, rules, atMs, root, marks: [ Id ], purse: { key, values, passes, back: to, undo: Id }, rest: { to, values }, proof }
```

- **The proof shows:** each mark belongs to a coin under `root`, or to an empty one. All these coins are for one person, whose current and lasting secret it knows. **`back` and the rest are for the same person,** or a thief would send themselves the rest, past every limit. The purse holds one asset, what goes in equals purse and rest, and every amount is below 2^128. The purse keeps to the limit, and its passes and `undo` are right (below).
- **The rules check** that no two marks in it are the same.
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
- There is no sender and no entry before. *How the log bounds how often somebody makes ready and pays, without knowing who it is, is open:* its limit on work goes by person ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)).
- **It has some 7 KB** (reckoned): an ML-DSA-65 key and signature 5.3, and a note sealed to the payee with the random bytes of their values 1.9. A purse is one whole row, so it gets votes at once (Spec 10 §3).
- *The payee* checks that the note fits the values. A false one loses the payer's money and gives the payee nothing, so they see at once that they weren't paid. How a device finds its notes is below. What one's coins hold is also kept in the group of the person's devices, since a coin whose content is lost is lost.

**3. Buying and paying out, without the person showing**

Whoever sells an asset for money, or pays out money for it, is called the *desk* here. It knows the person anyway, from the purchase or the bank account.

- **Buying:** the device gives the desk a fresh sealed name. The issuer's entry makes the asset straight into a coin for it, or the desk pays it from purses of its own.
  - *Made for each purchase,* it needs no proof. Everybody sees that so much was made and when, and not for whom. Sold in a few fixed amounts, one purchase looks like the next.
  - *From a stock,* nobody sees single purchases at all: the issuer makes round amounts for the desk beforehand. What everybody can count then includes what isn't sold yet. The desk needs a purse for each sale.
  - The sealed name may be that of one of the person's names (§5), and the desk doesn't learn which. It signs a receipt with the sealed name and the amount *before* it is paid, so whoever gets nothing can show it.
- **Paying out:** the desk gives a fresh sealed name of its own for this one payout, and the person pays to it from a purse. So the desk knows whom to pay, and not which of their names had the money. Everybody else sees a payment like any other. The desk takes out and destroys what it got in round amounts, for many payouts together. *A payout is bound by the limit for a day like every payment.*
- **A sealed name is used once.** Used twice, it shows that both belong together.
- **What the desk still knows:** who bought how much and when, and who was paid how much and when. Together with a shop it can guess, if both lists lie in one place. **What helps are few amounts, each bought often:** with an amount that practically nobody else buys they guess right 93 times in 100, even after a week's wait; with one that is bought 20 times a day, 4 times in 100 after one day (aba5, reckoned). Waiting helps only on top.
  - *A client* buys rarely and much, and never because something was just paid. Nothing helps somebody who buys and then pays the same shop each week: after seven weeks nobody else fits.
  - *The desk* neither combines purses nor runs the relay. Whoever runs both a desk and a shop keeps the two lists where nobody can match them, and of the desk's only what the law asks for.
- *Whether a desk may pay out without knowing where the money came from* is a question of law in each country, and not decided here.

**The limit for each day.** Otherwise an open phone empties everything at once, whatever rights the account gives it.

- **A purse has one number *j*,** hidden, below the number of payments a day that stands with the person's limits, 32 if they say nothing else. Its passes are the marks for "day, *j*" for the next seven days, each sealed with random bytes. Paying opens the one for the day of its date. **The ledger keeps it until that day is over, and takes none twice.** So nobody pays more often than that in a day, however many purses are ready. A shop or a desk sets a higher number, and nobody sees who has one.
- *How much a purse may hold* stands hidden in the person's row (`daily`), beside that number: up to four assets, each with its amount. An asset that isn't there can't go into a purse. The numbers *j* are shared by all assets, so nobody needs an exchange rate. The limit holds for the person and not for each device.
- **Two purses of one person show nothing alike,** unless both have the same *j* and pay on the same day. The second is refused then, and whoever watches sees that the two belong together. So a client gives each purse a number that no other one has, and none that was used today.
- *Only a step changes `daily`,* and so only the person's keys. **Every change counts as a raise,** since nobody can see which it is: it takes all that raising a right takes in that account. *What that costs:* lowering it takes as long as raising it. Whoever is in a hurry switches the phone off.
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
- *The marks of coins stay for good,* 32 bytes and their row each.
- *How old `root` may be:* as above for seats.
- *Contracts* see such money only once it has come out. Hidden amounts inside a contract are another step ([17-LAWS.md](17-LAWS.md) §12).
- *Whoever loses the lasting secret* gets no other one in this row. They begin as a new person.

**What went, and why nothing is missing** (one pass on 2026-12-23): days and an end for the purse, since the passes already bound it. A way back for anybody, since the owner has the key. A pass for each number and day in every purse, since one number is enough. Amounts of one digit on the way in, since the parts in one entry add up again anyway. A number of payments a day for the whole ledger, since each person's own costs the same. An address on a note, since `to` can begin with it. The lasting secret inside the coin, since the person's row already ties it.

## 5. A person that is only a name

*From `PROOFS_BY_DESIGN.md` §10. Design; nothing is built.* Somebody admitted once can act under a name that nobody can connect with them. **In the ledger a name is a person like any other,** with a first key of its own. What differs:

- **Taken off the list, a name loses what is scarce and never its money.** Elsewhere a name rests unless it proves each week that somebody admitted stands behind it. Here that proof is asked only for what is counted for each human: a vote, a validator's place, a share of what the log can take in. Otherwise whoever keeps the list could freeze everybody's money by taking them off. *Open:* how somebody who was taken off still gets an entry in to move their money, once the log holds back by person.
- **All its keys lie in the names' own box,** and both secrets. Helpers can't bring them back, or together they could uncover the name. It names no helpers in its row either. **So whoever loses all devices and the code loses the money too,** and a client says that before the first payment to a name, together with the amount from which on it advises against.
- **How many devices it has shows in the row, and when they change.** *Proposed:* a name has one standing device whose main key all the person's devices can work out, so it needs no account of several members. After a removal it takes a new key.
- **A name that votes or puts entries in order does so with a key of its own, on one device.** Two votes for one place are a lie and end that voter's say (tested by ae12), and two devices with one key would do that by themselves.
- **Whoever validates does so under a name that they use for nothing else** ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §5), since it shows each hour whether they are there.
- *Several names of one human* pay each other only in coins.

## 6. Freezing, chosen by each asset

*Built:* `crates/rules/src/freezing.rs`, `formal/lean/ChronologLedger/Freezing.lean`, and `freeze` and `release` in the kit. The laws are in `FreezingSound.lean`.

### 6.1 Who may

An asset's definition has the field **`freezer: null | Id`**. It is set when the asset is defined and never changes, as nothing in a definition does. In a genesis it can be a name, such as `["creator"]`, or the id of an account with a program, which is known before it begins ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)).

- **`null` means that nobody can ever freeze this asset**: not the issuer, not the log's owner, not the voters by an act in the ledger. A new program could, as it could do anything, and it is announced beforehand (Spec 12 §4).
- Otherwise that id may freeze and release accounts **in this asset only**. As a rule it is the `account` of several people, so that some of them have to agree, and those can change while the id stays. If all who could speak for it are gone, what is frozen stays frozen.
- **The id of an asset says whether it can be frozen**, by the lowest bit of its last byte. The whole definition is in the hash, the freezer included, so nobody can hold any of an asset whose id has a wrong bit (`canFreeze_marked`):

```text
h          = SHA-256("chronolog-ledger/asset/v1" || CBOR(definition))
resourceId = h with the lowest bit of its last byte set to 1 if there is a freezer, and to 0 if there is none
unit       = SHA-256("chronolog-ledger/unit/v1" || resourceId || unit id), with the bit of the collection
```

- **A contract sees it too**, for any id it has (`can_freeze`): it reads no row for it. It tells whether and not who, which is in the definition. And "no" means "if this asset exists, nobody can freeze it", which is enough for a stake, since nobody can pay in an asset that is not defined.
- **A client shows it with the asset**, before somebody takes it for the first time. The approval window does, for each asset that a transaction names.
- Freezing is all it allows. The freezer cannot take, move or burn what is frozen.

### 6.2 The acts

```text
freezes: [ { owner: Id, resourceId: Id, unit: null | Id, freeze: bool, reason: Id } ]        0 to 8, each account once
holders: [ { owner: Id, resourceId: Id } ]                                                   whose the laid rows are that it takes from
```

- **Who agrees:** the freezer signs the transaction, or is an account with a program that is asked and agrees to the whole deal (`agrees: deal`, as for the mark of what is carried out). One that merely says yes to its own part has not frozen anybody. An `account` treats it like whatever its members decide. There is no right to hand this on.
- **A freeze may stand beside anything else.** It holds from the end of the transaction that brings it. What the same transaction takes is judged by what was true before, so releasing somebody and paying from their account are two transactions.
- `reason` is the hash of a text. The text says why, on what ground, and where to object. The ledger does not read it, and the freezer owes it to the person. In a private ledger, and wherever a guess at the reason would hurt somebody, the text begins with 32 random bytes.
- Freezing what is frozen already replaces time and reason. Somebody can be frozen before they have anything.
- **Each pair of holder and asset has a topic of its own,** `frozen/<H("chronolog-ledger/frozen/v1", owner || asset)>`, with one row that is there while they are frozen: since when, whose, of what and why. Only the asset's freezer ever writes there. *Why not in the holder's topic:* anybody can define an asset with themselves as its freezer, and could then take places there again and again, and hold up the payments of somebody who holds none of it. *Why not in one topic for the asset:* each payment in it would wait for every freeze of anybody else, and for whoever decides about that topic.
- **Whoever takes something of an asset that can be frozen reads the topics of those it is taken from.** The id says whether this is needed, so a payment in any other asset costs nothing more. For a balance the holder stands in the transaction. For a row that was laid, only the row says whose it is, so the transaction names them under `holders`; a wrong or missing name is refused (`freeze:holder_not_named`), and the kit fills them in. So the topics of a transaction still follow from its bytes alone (Spec 14 §3).
- **A freeze is a transaction like any other, and its place in the order decides.** No signed state that may be some minutes old stands between: whoever judges the payment has that topic at that place, or is shown it as any other row.
- Every act is in the log with its reason's hash. In a public ledger everybody can count them.

### 6.3 What a frozen holder can still do

**One rule: nothing that a frozen holder has of this asset leaves them, and no terms are attached to it** (`asset:frozen`). Whatever is taken from their balance or a row of theirs has to go back to them, free. So what they have never gets less (`frozen_keeps`).

**Who holds what.** Whoever's id a balance or a row lies under, a person's or a contract's. To stop a contract one freezes its id.

*A row that is bound is the exception* ([Spec 17 §2](17-LAWS.md)): its owner gave it out of their hands before, until a day that hasn't come, so whoever it was meant for may still take it. Someone who expects to be frozen can bind what they have for somebody they trust, as they could have paid it to them.

| | While frozen in asset A |
|---|---|
| Receive A | Yes, from anybody, also a refund or what a contract owes them. It stays there |
| Send or burn A, or put it into a contract | No, also not if as much comes back in the same transaction |
| Lay A in a row | No |
| Take a row of theirs back | Yes |
| Somebody buys from an offer of theirs that isn't bound | No |
| Someone uses a right on their money | No. The right stays and works again after the release |
| They use a right on somebody else's money | Yes. That is not their money. The freezer can freeze that account too |
| A contract that holds A since before | Goes on. The money is the contract's until it pays. It can be paid to others, also with the frozen person's signature. Who wants to stop that freezes the contract, with everybody whose money is in it |
| Everything else: other assets, members, signing | Yes |

- **An id is frozen and not a human being.** Somebody with a second id has a second account, and what left before the freeze is gone.

### 6.4 Vaults

> This is what is built. [28 §3.2](28-WHAT-IS-LEFT-TO-BUILD.md) changes it: a freeze away no longer holds up an exit.

Home's asset and the asset that stands for it away are two assets, each with a `freezer` of its own or none. A freeze in one does nothing in the other.

| | |
|---|---|
| Somebody frozen **at home** | Can bring in nothing new. An exit is paid into their frozen account: they receive it and cannot send it on |
| **The vault itself** frozen at home | It pays nobody until it is released |
| Somebody frozen **away** | Cannot burn their claim, so cannot leave, and cannot be paid out by a request |

- **A freeze is a transaction like any other.** It is a step, it needs the freezer's signature or contract, and a post lists it. So the signers of the other ledger cannot invent one.
- **`Refused` is then a true answer to somebody's request** (Spec 07 §5): the state has their account frozen, and the transaction is refused.
- **So a request is no promise against whoever may freeze the asset.** If they work with the other ledger's signers, those hold the exit back until the freeze is in. A client says so where it shows the vault's terms, before a deposit: whether the asset *away* has a freezer, and who it is.
- **What is put up in a `watch` is in an asset that nobody can freeze,** or its freezer could keep others from asking until a false post stands. The contract refuses to begin with another one (Spec 07 §6.2), so nobody has to remember to check it.

### 6.5 Ku

**Ku has no freezer** (`freezer: null`). So nobody can ever freeze it, and its id says so. Since `freezer` can't be added later, changing that would mean a new asset and an exchange of the old one.

## 7. Decided here

1. **The id of a named request is a plain hash of its name** (2026-12-23). With a secret in it, a device had to list the ids under older secrets, and whoever lost all devices could pay a bill twice.
2. **One rule for a freeze: whatever is taken from the holder goes back to them.** A list of forbidden ways would miss one.
3. **The bit stands in the asset's id** and not in the context (§6.1). In the context it would need the definition's row, and would say nothing of an asset the transaction does not name.
4. **Whether one holder is frozen in one asset is a topic of its own.** In the holder's own topic any stranger could hold up their payments with it, and in one of the asset every payment would wait for every freeze (§6.2).

**Open:** Chronolog's account group has to follow the account's list of devices, and the devices have to carry each removal into every ledger (§3).
