# From a payment to its finality with the least work

Status: the agreed direction, 22 December 2026. **Built, in Chronolog 0.8.0 and used from there:** batch certificates and their trees of topics, checkpoints, and the order that members agree on. **Not built:** changes of who may do what in the same sequence, holds, dropping old signatures once an archive has them, one proof for a batch, and entries without a carrier. It is for ledgers under a committee first. Ordinary pages follow when the questions in section 4 are answered. It says what an ordered ledger has to do for each payment, what of today's work is only a consequence of how it was built, and what Chronolog has to change. What things cost today is in [COSTS.md](COSTS.md).

It builds on Chronolog's designs `PROVEN_LOGS.md` and `STATE_TREE.md` (branch `proven-logs`) and on the study of fast proofs (spec 08, branch `proven-kernel`). The kernel in Rust is taken as given.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when persons are built.

## 1. In short

- **One sequence for the whole log.** The authority's facts (who belongs, who may do what, who the committee is) are ordered in the same batches as the payments. Then there is one kind of finality. The authority needs no closings of its own, and nothing waits for one.
- **One batch is the unit** of ordering, signing and state root. A proof covers one batch or several in a row.
- **Each payment runs once**, in its settled order. Before that a member only checks its signature and sets the amount aside.
- **Each signature is checked once** in a process, on several threads. A payment carries one signature and not two.
- **Heavy signatures are kept for a time, not for ever.** The header still names them by hash.

| 4 members | Today (measured) | Then (estimate) |
| :-- | --: | --: |
| CPU per payment and member, 3 payments/s | 167–174 ms | 7–10 ms |
| CPU per payment and member, 100 payments/s | not reached: most is about 6/s | about 1 ms |
| Until final, no network delay, median at 3/s | 2.1 to 5 s, first runs on a busy machine | under 0.1 s |
| Bytes of one payment | 17.4 KB | 3.5 KB, later about 0.2 KB |

## 2. What the work is for

A payment is final when five things hold. Everything else is overhead.

| What must be true | The least that gives it |
| :-- | :-- |
| The payer wanted it | One signature check, once |
| Everyone who needs it has it | The payment, sent once to each member |
| It has one place in one order | Agreement on a list of ids, once a batch |
| The rules allow it at that place | Running it once, in that order |
| Others can rely on the result | One signature a member over the order and the state together |

Today's work beside that: a second signature for each payment, by the member who writes it into the log. Closings of the authority by every member, for almost every batch, each checked by all others. A second fold of nearly every payment. The whole payment written as hex inside a fact. The settled chain and the authority's finality decided again as facts arrive.

## 3. Why the authority has closings, and how they go

**What they are for.** Authority facts are ordered by the time their author states. Someone can always date a fact earlier than facts others already hold. So nobody knows which role counted at 12:00 until signers say "nothing dated before 12:00 is taken any more". That statement is the closing. It comes `quietMs` (0.5 s) after the last entry the signer heard of, which leaves time for facts on their way. The ledger has to wait for it, because a role taken away a moment ago must count.

An ordered ledger has a better answer to the same question. Whether a role counted is a matter of place: the removal is before the payment in the sequence, or it is not. A committee that agrees on the order of payments can agree on the order of removals with the same signatures.

**The change.** A batch can hold authority facts. They stand first. Every fact is judged by the authority as it is at its own place. The header no longer names an authority cut, and the state root covers the authority too.

| | Today | Then |
| :-- | :-- | :-- |
| Floor under finality | `quietMs`: 0.5 s | None |
| A removal acts on | Facts dated after it, once its window closed | Everything after it in the sequence |
| A removed member who backdates | Can, back to the last closing | Cannot: its fact comes later whatever date it bears |
| An admin's act made offline | Refused as late after the window | Acts when it is ordered, unless what it touches has changed since its author looked. Then it is refused, and the author is asked |
| A right I have seen granted, my clock being slow | May be missing at the date I write | Counts: my fact names the height I saw |
| A new committee | Rules about cuts, dates and who closes last | Orders from the height after the batch that names it |
| A payment and a removal in one batch | Settled by their dates | The removal comes first, so the payment is refused |
| Signatures a batch, one a member | Votes and a closing | Votes |

The two faults this ledger found in Chronolog, an authority that could not change its own signers and closings that never came under steady writes, were both faults of the second finality. Without it there is nothing to get wrong there.

**Every fact names the last batch its author had seen**: the number of its step (section 4), height and digest. Two rules rest on it:

- *It stands only above that very batch.* So whatever its author relied on is there when it is judged. No clock is asked. The digest matters, not only the height: dishonest signers who show two people two histories cannot take a payment made in one and place it in the other.
- *An act of the authority can be stale.* Each fact of the authority names what it touches (a person, a role, a key, the policy) and the last change to it that its author had seen. If somebody else has changed it since, the fact is refused, and its author is shown the change and asked again. It names the change and not only a height, because another orderer can give up the very change the author saw. So a removal or a grant made on a plane does not undo days later what was decided meanwhile. What a person did to their own entry does not count as such a change, or they could dodge their removal by it.

**What speaks against it, and the answers**

1. *The authority no longer stands apart from the committee.* This is the largest loss. Today other keys can close the authority. So it can replace a committee that is gone, and also one that refuses to go. In one sequence, more than a third of a committee, or a single orderer, can leave its own removal out for ever. What gives this back is the **step** (section 4), for both cases: the people sign it, and those it replaces don't order it.
2. *The orderers can hold a removal back for a while.* In a committee the proposer changes with each height, and forced inclusion (spec 10) demands what the honest members have held for a while. A single orderer can hold back anything, also today where the same key closes the authority. So a removal that a member has seen, but that is not ordered yet, already counts against the removed one in what the member's device does by itself: what it writes, what it proposes (unless the entry is demanded), to whom it sends. Two limits:
   - It counts only if its author has the right to remove in the **settled** authority. Seen early, a fact may take rights away and never give any.
   - It is **never used to judge what others wrote**, and never changes how a member votes. A vote looks at the chain and at the batch, and at nothing else a member happens to have seen. Otherwise members with different views would refuse each other's batches, and the ledger would stand still.
3. *Admission.* People join by facts of their own, with an invitation or a link. The orderer takes such a fact as it takes a payment, and checks it before it proposes it. The newcomer waits one batch, where it now waits for a closing.
4. *Several authority facts in one batch.* They run in the order the proposer lists them, each judged by the authority the one before it left. If two admins remove each other in one batch, the one listed first stays and the other's removal is refused, because its author is no admin any more. So the proposer picks the winner when both arrive within one interval. A fixed rule would take nothing from it: it could put one of the two into the next batch instead. And an order by hash would hand the choice to the authors, who can try hashes until one is low. The authority's own rules see to it that the last admin cannot be removed.
5. *Dates.* Everything that runs out is compared with the batch's time, or an old date would revive it: payments, roles for a time, invitations, delegations. The payer's clock then decides nothing, and a payment has one `now` with all others of its batch. A proof needs that too. A fact dated after its batch is not ordered yet.
6. *The page's other domains.* **There is one chain for the log, with one set of signers.** A domain that needs other signers is a log of its own, tied in by answers with evidence (`PROVEN_LOGS.md`). So a ledger under a committee stands beside a page and never inside it. A dead committee stops only its ledger, and no signer has to hold what belongs to others.
   - A domain *in the order of its authors* (people work offline) asks what the authority was at a date. That is the authority after the last batch dated then or earlier. Its closings stand in the same chain: a batch names the facts of that domain that are decided, by root and count, `through` the latest date that its members have known for `quietMs`. So **a closing waits there**, where that is of use. A domain that has to wait for a fact keeps its old `through`. No member votes against a batch because a fact is missing from it, or one late fact shown to one member could stop every domain. A proposer can therefore leave a fact out. But facts are listed as they arrive, and each proposer until its date is closed can list it, so one honest one is enough. (Forced inclusion, spec 10, covers ordered domains only.) An unlisted fact is therefore always a reason to make a batch, also in a quiet log.
   - A *private domain* the signers cannot read: they sign its sealed entries and say "no state root". For this the envelope shows its date and is signed by its sender. So the signers can check date, sender and repeats, and nothing about the content. Readers drop an entry whose content bears another date. The price: such signers learn who writes when, and today's envelopes can hide the time. Chronolog has no such orderer today: one that cannot read orders nothing. A member who can read it signs the root, as in `PROVEN_LOGS.md`.
   - If the signers stand still, every domain stops becoming final. Writing and reading go on.
7. *Withdrawals.* **In a domain with an order nobody can take an entry back, neither its author nor a moderator nor the voters.** Chronolog refuses it (`AUTHORITY_WITHDRAW_ORDERED`). Otherwise one person could stop a payment for good before it is final, and afterwards change a state that others have signed. What may enter depends on the entry and the chain alone, so that every member sees it alike.
   - The *content* of a settled entry can be hidden (`hide`), such as the note on a payment. The entry, its outcome and the state stay as they are.
   - Whoever must be stopped loses the right to write, from that place on. In a ledger run by its members that takes the voters. A payment that has run is undone by another payment. A payer who regrets a payment lets it run out, if it was not ordered before.
   - In a domain in the order of its authors `withdraw` is still there and takes an entry out of the state on every device. So a ledger in that order gates `moderate`.
8. *A new committee that cannot act.* A mistyped key, or members who are offline or lack the state, and the chain stands still after the change. A change of signers is a step (section 4), signed by the owner's keys or by more than two thirds of the parties. So nobody can bring in friends without them. Each new machine signs a trial text before anybody signs the step, so a mistyped key never gets into it. If the new ones can't act all the same, the next step names others.
9. *Pages nobody orders.* Where only the members' own devices make things final, and none is always there, the authority keeps its closings. So Chronolog has two rules for the authority, and a page that goes from one to the other needs a last cut. That is a real price. It is paid once, in Chronolog.

## 4. Another orderer: one step

*The rule is Chronolog's (`docs/ORDER_RECOVERY.md`, branch `order-recovery`; decided, the code is being written). This section says what it means for a ledger.*

**A step names who orders from now on, and the keys it is signed with decide whether it waits.** It is the only way to another orderer, whether the old one hands over, is lost, will not go, or its key was stolen. Those it replaces aren't asked, and it isn't ordered by them. The new orderer's first batch says which batch it goes on from.

| | Keys | At once | One alone |
| --- | --- | --- | --- |
| An owner | The passkey, the recovery code, more than half of the devices ([13-people.md](13-people.md) §4) | Any two | After the waiting time, 7 days by default, unless it is stopped |
| Several parties | The account of each | More than two thirds, settled in rounds | Never |

- **A log has one chain of steps,** whatever they change: who may decide, who orders. **Every batch names the last one by number and hash.** Within one chain of steps the batch with the higher number is later, then the one with the greater height. *Between two chains the numbers say nothing:* a device that goes over to a stronger step can come from step 4 to another step 3. There the chain of steps decides, by its hashes. Two different batches at one height under the same step prove that their signer lied.
- **It changes who orders and nothing else:** the program, `noticeMs` and the time from which a waiting change of the rules counts stay as they are ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §4).
- *Where nobody can sign it any more,* the orderer can't be changed. Whoever opens a ledger sees who can.
- *Whoever orders has no other right.* Their key signs batches and is no device of an account.
- **The new orderer first enters what was given up, in its old order,** and only then anything new. So a removed device or a freeze is back before anybody can use the gap. No device can check that.

**A device goes back by itself, but over nothing it has held for longer than 7 days on which it was in touch, by its own clock.** Then it asks its person. *Proposed, being modelled:* only time counts in which it could have heard of a step, so that a phone which was off for eight days follows by itself. **Every contact counts that brings a batch or "nothing new", also with a mere host.** The time between two contacts counts, but one day at most, and what a contact brings is judged before its time is added. *If only the word of those counted who can sign a step,* a dishonest owner would keep silent, no time would ever run, and they could take back last month's payments on every device. A host that hides a step gets no more than that the device asks after seven days.

- *So a phone that is opened once a week follows by itself for some seven weeks.* That is meant: it had few chances to hear of the step, and its person would have no more to go by than the phone has.
- **It never does so silently.** If entries fall away that the device had shown as final, it says which ones, since when it had shown them, and what has become of them. The older they are, the more prominently it says so.
- *Against a dishonest owner* the limit protects only on devices that were in touch on seven days since the payment. Whoever relies on a large one keeps a device online for that long.

**What a device stores for it.** It stores with each batch when it came, and keeps the state it may have to go back to. A fact that names a batch which was given up counts as having seen the one the new chain goes on from. If it relied on something that fell away, it may be refused, and its author makes it anew.

**What happens to payments that are given up.** The device sends its own person's again. They still carry the payer's signature, so most enter with the same outcome. One is lost if its payer has meanwhile spent the money otherwise, or if its end time has passed. An entry sealed for the old committee (spec 10) is sealed anew. Paying again uses the same `once` or the same running number, so only one of the two counts.

**What "final" means, then**

- **Final** as soon as it is certified. Enough for a coffee: it goes away only if somebody makes a step *and* the payer has spent the money otherwise, or the entry has run out.
- **How long to wait is for whoever relies on it,** by the worth of the thing. What pays out by itself has a time in its settings, an hour by default, by the clock of the device that pays. After 7 days in touch a device doesn't go back by itself any more, and what wants to wait for that goes by the same count.
- **A vault or another log** counts by the dates of its *own* batches ([06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md) §1).
- *What a person sees:* "Final since 14:05. If Ada changes who keeps this ledger in order, it could still be taken back until 30 December." That is the date for a device that is in touch every day. One that is rarely on says what is left: "for 5 more days on which this phone is online". If it happens, the line turns to "Being sent in again", and then to "Final" or to "Doesn't count: Ada had already spent the money", with the old certificate as evidence.

**In numbers,** at 3 payments a second (computed):

| | What can be lost |
| :-- | :-- |
| The orderers are gone, and whoever decides is honest | A standstill until the step, and only payments that no reachable device holds |
| The orderers are dishonest, whoever decides is honest | What they split off or made last, for those who had not heard of the step |
| Whoever decides is dishonest | Up to 7 days of payments, 1.8 million, on devices that follow by themselves. Payers can spend that money again. Going back further, the devices ask, but whoever comes new follows |

Whoever decides can never forge a payment, since they have no payer's key.

**A page and its host** go by the same step: the owner names another host with two of their three keys. Writes the old host certified last are still signed by their authors, and whoever holds them sends them to the new one. *Open:* the old host also carries the page's address, so the step saves the data and the rights and doesn't move the people; and files only the old host had are lost.

**What went, and what does it now:** a recovery quorum with keys of its own, the end act and the start act: the step. The hour between end and start: the new orderer's own duty to ask for the newest batch. The span of an hour by the chain's dates: 7 days by the device's own clock, so a quiet ledger needs nothing extra. Addresses outside the host: a header with a later step makes a device ask for it. *What is lost by it:* a final entry can go away by itself for longer, though only after a step.

**Checked by models.** `OrderTerms.tla` in Chronolog has the step and how far a device goes back. `formal/tla/SequencedAuthority.tla` has what an act or a payment counts for at its place, also after a change of orderer. Three runs each leave one rule out, and all are caught.

| Run | Orderers | Batches | Changes | Readers | Facts | States |
| :-- | :-- | --: | --: | --: | :-- | --: |
| `SequencedAuthority` | honest | 3 | 0 | 2 | grant, removal, payment | 7,702 |
| `-change` | honest | 3 | 1 | 2 | the same | 1,305,060 |
| `-fork` | sign two chains | 3 | 1 | 2 | the same | 1,937,607 |
| `-long` | sign two chains | 4 | 1 | 1 | grant, removal | 32,940 |

*What no run covers:* two changes of orderer together with facts; batches with several facts; entries that are entered again; how a committee agrees inside itself (taken as given); and whether the ledger always gets going again. Withdrawals aren't looked at by any step of an ordered domain, so there is nothing to go through; the code has to be tested for it.

## 5. One fold

**Why 1.5 to 2.1 today.** Two reasons, and the order is the smaller one. Chronolog keeps two states of a domain, the settled one and the one on the screen. When a batch settles while newer payments are already on the screen, the settled state is folded forward by itself, and the same payments run a second time (`log-session.ts`, where the final prefix is "folded on from the last one"). That is why even a single writer has 1.8. Only the rest comes from members who saw payments in different orders.

**Then: nothing runs before it is ordered.** What a member does when a payment arrives:

1. check its signature, on another thread;
2. look at the settled state: does the account exist, was this payment not made yet, has it not run out;
3. set the amount aside: settled balance, less what is already set aside, covers it. For a row that was laid, or a thing's state: it is as it was, and nobody else set it aside.

That takes microseconds beside the signature, and changes no state. A contract's program can run here against the settled state, as a forecast.

| The person sees | It means |
| :-- | :-- |
| *Sent* | This device checked it and set the amount aside |
| *Received* | A member holds it. No signature: a word over the link |
| *Final* | Its batch is certified, and it ran |
| *Refused*, with the reason | It was ordered, and at its place the rules did not allow it |
| *Ran out, nothing was paid* | It was never ordered, and can no longer be |

**When a hold ends**

- *The payment ran:* the hold goes, and the settled balance shows the payment.
- *It was refused at its place:* the hold goes at once, with the same batch. The person sees "Refused: the account held too little when its turn came", and the amount is free again.
- *It disappeared:* until its end time the device sends the same payment again, which is harmless, since one content counts once. The hold ends when a batch **dated after the end time** is certified. The device's own clock is not enough, because a slow ledger could still order the payment. Then the person sees "Ran out, nothing was paid", with a button that makes a new payment.
- *The ledger stands still:* the hold stays, and the person sees "Not decided yet: the ledger has stood still since 14:05". Paying again some other way would risk paying twice.

- The balance shows as "100, 20 of it on the way out". Money coming in shows as *coming*, and can be spent when it is final. With finality in a fraction of a second nobody needs to spend it sooner.
- What the forecast cannot know: a payment from another device of the same account, or an offer that somebody else takes first. Then *sent* becomes *refused*. Today the screen can be wrong in the same cases.
- The settled state is a root and a set of changed nodes. A member that needs the state three batches ago keeps three roots, not three engines.
- Members who sign run the batch after it is certified and before the next vote, because the next header names the resulting state. Payments that touch different accounts can run at the same time. The rest runs in order.
- The tree is hashed once a batch and not once a payment. A dispute about one step needs the root after each payment, though (spec 07). With the new tree that is about 40 small hashes a payment, some microseconds, so the roots between can be made where disputes are used.

## 6. Signatures

**One a payment.** A payment carries two today: its payer's, and that of the member who wrote it into the log. The second says only who carried it. The payer's signature is enough to admit it, if the log's rule says "a valid payment by the holder of an account may enter". That removes 5.3 KB, one signing and one check. Against floods the carrier is limited by its link, and an account by a number of open payments and a smallest balance.

**The payer's key** stands in its account from the first payment on. Later payments leave out its 1,952 bytes.

**Checked once.** The result belongs to the entry (id and signature hash), whoever asks. A vote seen as a frame is not checked again inside a certificate. The signature cache gets by without hashing (0.4.0).

**On threads.** ML-DSA has no cheaper way to check many signatures together that this design could rely on. What works is more threads, and native code: `node:crypto` takes 0.43 ms (median) where our WebAssembly takes 0.7 to 1.4 ms. One thread checks about 2,300 a second. A proof is what truly checks many together.

Handing one check to another thread saves nothing. It costs the first thread 0.68 ms of its time, as much as the check itself. Four together cost it 0.69 ms instead of 2.98, eight 0.90 instead of 5.95 (measured with Chronolog's workers and its WebAssembly check). So a member that keeps up, with one or two signatures at a time, checks them itself. **For later:** a member that catches up gets hundreds at once and would gain. `openLedger` gives Chronolog no workers today.

**A smaller check.** The study of proofs (spec 08) wants payments signed with a hash-based scheme (FORS), because it is far cheaper to prove. It would help members as well: a check is some 210 hashes, far under 0.1 ms, instead of 0.43 ms. The signature is as long (3.3 KB, or 6.5 KB at the strength of ML-DSA-65). The prices are new rules: each key signs once, the account notes the last 64 keys used so that payments may arrive out of order, and a device makes a new set of 256 keys (about 6 s in the background) every 200 to 250 payments, signed with ML-DSA. These figures are that study's, computed and not measured. This design works with either.

**One a member and batch?** With closings gone, a height costs a proposal, and two votes from each member: 9 signatures with 4 members. They already carry everything, since the header names order, authority and state. A protocol with one vote a height exists: each vote also confirms the batch before. It would save half, and cost finality one height later and a new proof of the protocol. At 4 batches a second and 4 members, votes take about 3% of one thread. **So keep the two votes**, and look again when a committee has 50 members or more. With one orderer it is one signature a batch.

## 7. The batch

```
header   step (number and hash), height, prev, atMs, certificate of the batch before, domains
domains  domain → { entries, count, through, state before the batch: format and root, or none }
entry    hash of the content, hash of its signatures
```

- `domains` and `entries` are roots in the form of the state tree, with its salt. So one payment can be shown to be in a batch, and someone who is shown one domain sees no ids and no counts of the others. Today the ids are under one flat hash, which takes the whole list.
- The hash of the content is what names a payment. ML-DSA signs with chance, so one content can have several valid signatures. Two entries with one content are one payment, and the first one placed counts. No member votes for a batch that repeats one. If a repeat is certified all the same, every replica skips it: it changes nothing, and nobody stops over it. To know repeats, the state of a domain holds the contents of its window, and so does a checkpoint. Old contents leave it only in a batch that has facts of the domain, or a quiet log would change its state by itself. Where the payer's next key number already makes a repeat fail, a ledger needs no such list. What is older than the window does not enter. The authority has no window. Its facts are few, so their contents stay in its state for good, and an act made offline can still enter weeks later, if it is not stale.
- The authority's facts come first.
- The hash of the certificate before stands in the header because of forced inclusion (spec 10): each vote carries a list of entries that have waited too long, and a batch that lacks what more than a third of the weight has listed is not valid. The lists are weighed by the committee that signed that certificate, also when the next one is another. So after a change the old members stay reachable until the first batch of the new ones is certified: they may be the only ones who hold a demanded entry. The first batch under a new step owes no lists. With one orderer there are no lists.
- A member has one list for the whole log, limited in the same three ways. The room kept for demanded entries is shared by all ordered domains. Domains in the order of their authors are not in it. Whether an entry has run out is judged at the batch its list belongs to.
- `atMs` is the one `now` of the batch.
- A log that has been quiet for a few seconds gets one more batch, which names its last state. Someone who has to show a result can ask for it at once. A batch without facts of a domain changes nothing in that domain's state. Both hold in Chronolog today, and must hold for each domain by itself.
- The state's own list of its history gets one line a batch and not one a payment: the root of the entries and the root of the outcomes.
- The committee is not in the header. Its id is in what the members sign. The id covers the step that named it.
- The authority has a line and a root of its own. The rules of a payment domain may read roles, so the outcome of a payment rests on both roots.
- Which state format a domain needs is checked at its opened line. The root alone does not show it.
- A proof is not in the header. It comes later, there can be several, and nobody waits for it. It says: the rules lead from the root in header *a* to the root in header *b*+1, over the entries between. One proof can cover many batches, each with its own `now`, for about 10 hashes a batch.

A payment is final with its own batch. That its *result* is certified comes one batch later, because a header names the state before it. Whoever wants to show a balance to outsiders waits for that. The members know it as soon as they have run the batch.

**Whoever signs stores first and sends afterwards.** A proposal, a vote, a certificate of one orderer: each is written down for its height before anyone sees it, and a second one for that height cannot be written. An orderer whose calls are repeated after a conflict could otherwise sign two batches for one height. A signer restored from an old copy asks **before** it signs anything. In a committee it asks a quorum for the height they are at, and signs nothing up to and including the one after it. A single orderer asks its own store and the replicas for its latest batch.

**When a batch is cut:** as soon as the one before is decided and something waits, but no more often than every 250 ms. A payment that comes alone goes at once. It is limited in entries, bytes and steps of work, and has room for all that can be demanded (spec 10). The payments themselves travel ahead of the batch, as now, so the proposer sends only ids.

| Payments/s | Batch | Every | Certificate for each payment (3 signatures) | Payments, each member receives | What limits it |
| --: | --: | :-- | --: | --: | :-- |
| 1 | 1 | payment | 10 KB | 3.5 KB/s | Nothing |
| 100 | 25 | 250 ms | 0.4 KB | 0.35 MB/s | Nothing: about a tenth of one thread's time |
| 10,000 | 2,500 | 250 ms | 4 bytes | 35 MB/s | Signatures: 4 to 5 threads. Running: 0.1 ms a payment at most, or several threads. The network: 280 Mbit/s |

(Computed.) So 10,000 a second is for servers in data centres. For a household or a village none of this matters, and one payment alone must be fast.

## 8. Bytes

| One payment | Today | Then | Once the signature is dropped |
| :-- | --: | --: | --: |
| Payer's signature | 3,309, twice as much in hex | 3,309 | 0 |
| Payer's key | 1,952, twice as much in hex | 0 (in the account) | 0 |
| What it says | 784, twice as much in hex | about 150, a fixed record | about 150 |
| Carrier's key and signature | 5,261 | 0 | 0 |
| Entry and envelope | about 100 | 64 | 64 |
| **Sum** | **17.4 KB** | **3.5 KB** | **0.2 KB** |

One payment a second for a year is 550 GB today, 110 GB then, and 7 GB without signatures.

**The certificates are as heavy.** At one payment a second each batch holds one, and its certificate is 10 KB, or 310 GB a year. They need not stay either: every header names the one before by hash. So the newest certificate vouches for all headers below it, as long as the same committee signed. **Keep** all headers (116 bytes each), the newest certificate, and the one at each change of committee.

**Must everybody keep payment signatures for ever? No.** Once a batch is certified, its members have checked them. They are needed again only by someone who does not take the members' word:

| Who | Needs them for how long |
| :-- | :-- |
| A disputed claim (spec 07) | Until its time to object is over |
| A prover | Until the proof is there |
| A replica that starts at the genesis and believes nobody | For ever, or a proof for every batch |

So each member keeps them for a set time that is longer than the time to object, and the policy names how many archives keep them for good (none, for a log that does not care). Because the entry holds the hash of the signatures, an archive can always show them, and nobody can offer others in their place.

## 9. With a proof for each batch

**Who makes it.** Anyone with the machine. The proof is checked, so its maker needs no trust: a member, a hosted service, the vault's owner. It covers as many batches in a row as are worth it.

| | Without | With a proof |
| :-- | :-- | :-- |
| Members of the committee | Check signatures, run every batch, sign | The same |
| Followers, newcomers, other logs | Run every batch, or take the committee's word | Check a certificate and a proof. Take the changed records and compare the root |
| Storage | Signatures for the set time | Signatures until the proof |

**Why the members still run.** They sign the state after a batch one round later. The proof comes seconds later. A member that signs without having run it can sign a false state. To free members too, the root in a header would have to lag behind the order until its proof is there, and nobody would learn an outcome before that. This is worth a second look only at rates where running the payments is the limit.

**A missing proof stops nobody.** Otherwise whoever proves could stop the ledger. A follower shows "agreed, not proven yet", and after a time it runs the batches itself. So somebody must keep the payments and signatures until the proof is there.

**What one costs a follower** (measured, spec 08, section 5: Flock, hash-based signatures checked inside, 20,000 accounts, a desktop). The last two columns are computed from section 6: what the follower would load and check instead.

| Payments | Proof | Check, one core | Signatures alone | Checking those as ML-DSA |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 391 KiB | 38 ms | 52 KiB | 7 ms |
| 64 | 359 KiB | 40 ms | 206 KiB | 28 ms |
| 256 | 523 KiB | 43 ms | 825 KiB | 110 ms |
| 512 | 534 KiB | 48 ms | 1.6 MiB | 220 ms |
| 1,024 | 555 KiB | 54 ms | 3.2 MiB | 440 ms |

So a proof of fewer than about 100 payments costs a follower more than it saves. Whoever proves gathers batches until there are a few hundred. Against hash-based signatures, which take far under 0.1 ms to check, the gain is in bytes first, and in time only above 500 payments at the least. In a browser 256 payments take 167 ms to check (WebAssembly, one thread), after 9 to 12 s to build the circuit, until there is a fixed key for checking. More than 256 cannot be checked there yet.

A proof never says that this is the one history. The certificate does. Both are needed.

## 10. Step by step

Today is one member of four at 3 payments a second, batches of 1.8, 167–174 ms of CPU a payment. The shares are from the profile, and signing inside a closing counts in both lines. "Then" is an **estimate** for the same rate and batch, from 0.43 ms a check and 1.9 ms a signature (`node:crypto`, medians), and 0.1 to 0.2 ms to run a payment in Rust.

| Step | Today | Then | What must be built |
| :-- | --: | --: | :-- |
| Run the payment | 80–85 ms, 1.9–2.1 folds | 0.1–0.2 ms, one | The kernel in Rust. Folding only what is ordered. States kept as roots |
| Set the amount aside | – (part of the fold) | about 0.01 ms | Holds beside the settled state, for accounts, rows and things |
| Make signatures | 12–14 ms, 1.8–2.0 | 2.4 ms, 1.3 | Closings and the carrier's signature go. Native signing in Node |
| Check signatures | 6–7 ms, 7.4–7.5 | 2.0 ms, 4.8 | The same, results kept by entry, a pool of threads |
| Take in others' closings | 9–10 ms | 0 | The authority in the sequence |
| Make closings | 7–9 ms | 0 | The same |
| Decide what is final | about 8 ms | under 1 ms | One chain: one certificate to judge, no search through held facts |
| Garbage collection | 7–10 ms | small | Payments as bytes, not as hex in JSON |
| Links, encoding, storage, the engine | about 35 ms | 2–4 ms, the least certain line | A fixed record, bytes from end to end, one write a batch |
| **Sum** | **167–174 ms** | **7–10 ms** | |
| The same at 100/s, batches of 25 | not reached | about 1 ms | |

**In a browser.** People's devices are members too, and most browsers have no ML-DSA of their own yet. Our WebAssembly takes 0.73 to 1.4 ms for a check and 1.5 to 5 ms for a signature (7.4 ms under load), on a laptop. Running a payment is taken as twice the native time. All sums are estimates:

| In a browser, for each payment | Signs batches, 3/s | Signs batches, 100/s | Follows and runs everything, 3/s | The same, 100/s |
| :-- | --: | --: | --: | --: |
| Make signatures | 1.9–6.3 ms | 0.1–0.5 ms | 0 | 0 |
| Check signatures | 3.5–6.7 ms (4.8) | 0.9–1.8 ms (1.3) | 2.0–3.7 ms (2.7) | 0.8–1.6 ms (1.1) |
| Run the payment | 0.2–0.4 ms | 0.2–0.4 ms | 0.2–0.4 ms | 0.2–0.4 ms |
| Links, encoding, storage | 2–4 ms | 0.3–1 ms | 1–3 ms | 0.3–1 ms |
| **Sum** | **8–17 ms** | **2–4 ms** | **3–7 ms** | **1–3 ms** |
| Of one thread | 2–5% | 15–37% | 1–2% | 13–30% |

A phone may take two to three times as long; that is a guess, and has to be measured. So a browser can sign for a ledger at the rates of a village. At 100 payments a second it should follow and not sign, and a phone should take the committee's certificate, or a proof, for the payers' signatures. The person who pays also makes one signature.

**Time to final** at 50 ms a hop, for a payment that comes alone: to a member, to the proposer, the proposal, two votes and the answer are six hops, 0.3 s. One orderer needs two, 0.1 s. Today the wait before the authority's closing alone is 0.5 s.

## 11. Attacks

| Simplification | What it opens | Answer | What remains |
| :-- | :-- | :-- | :-- |
| The authority in the sequence | Orderers delay a removal, or the admission of someone they dislike | The proposer changes. A removal that was seen counts at once against the removed | One orderer can censor, as today. More than a third of a committee can |
| | The committee is gone, or keeps itself in power by not ordering its removal | Forced inclusion, while less than a third lie. Beyond that a step | Where nobody can sign one: nothing. Several parties can't once a third of them refuse |
| | Keys of a former committee, stolen later, rewrite the payments and the authority together. Today that also takes the authority's keys | A reader starts from a head it knows. A step is signed by the people's keys and never by those that order | A newcomer who knows only the genesis |
| | A proposer chooses which of two admins stays | Only when both act within one interval | As with any order |
| | The authority's facts stand first. So a proposer can hold a removal until a batch that carries a payment of the removed one, and kill it | Any payment not final yet can be refused. The proposer changes | The proposer picks whose payment it is |
| A stale act is refused | Two admins who work together keep changing an entry, so that a removal of one is always stale | The person's own changes do not count. The author looks again and signs at once | A race, while there are such admins |
| The step | Whoever decides takes back payments | At most what a device has held for 7 days, and then it asks. Two keys of an owner, or more than two thirds of the parties | Those days. Newcomers follow it further |
| | Dishonest signers go on after it | Whoever holds the step takes no more of theirs. The others go back | Who was kept from hearing of it and did not wait |
| The batch's time is `now` | A proposer dates a batch early or late, to save or kill a payment that runs out | Time only goes up, and members refuse one too far ahead of their clocks (`maxLeadMs`) | About a second of play for the proposer |
| Nothing runs before it is ordered | A shop takes *sent* for paid. The payer sends another payment elsewhere | Only *final* is paid, and the page says so. It takes a fraction of a second | People who do not wait |
| | Amounts set aside for payments that never settle | A hold ends with the first batch dated after the payment's end time, and is only this device's note | While the ledger stands still, the hold stays |
| No carrier's signature | Floods of valid payments, and of false ones that cost a check each | Limits per link and per account. A link that sends false ones is closed | A check is 0.4 ms of the victim's time |
| Results of checks are kept | A false result is kept, or one check vouches for other bytes | The key is the entry: content and signature hash. A result never leaves the process, except from its own worker threads | |
| Signatures dropped | More than two thirds of the members make up a payment and say its signature is gone | Within the set time anyone can ask to see it, and a claim that cannot show it falls. Archives, or a proof | After that time, a log without archives or proofs rests on its past members |
| Old certificates dropped | A former committee signs a second past with keys it no longer needs | A reader starts from a head it knows. Certificates at each change of committee stay | A newcomer who knows only the genesis, as today |
| Old double signatures can no longer be shown | A liar gets away | Certificates are kept as long as payment signatures | |
| Proofs | An error in the proof system lets a false state through | The certificate is still needed, so the attacker must also own the committee. Members run every batch themselves | For readers who take the proof alone |
| | The one prover stops, or asks for a price | Anyone can prove. Followers run the batches after a time | Weak devices then rest on the committee's word |
| One chain for the log | Its headers show how busy the page is | Counts stand under the root, salted, for each domain by itself | How often a batch is made |

## 12. What helps every page

| Change | Ordinary pages |
| :-- | :-- |
| The authority in one sequence | **Later, where one host signs for the page.** Then joins, roles and key changes need one signature. In ordered domains a removal acts in a moment. In a domain in the order of its authors the removed one can still date a write before the removal, until that time is closed. The questions in section 4 come first |
| One chain for all domains of a log | Yes. One signature covers them all, and evidence about a right needs one header |
| A state kept once and not folded twice | Yes. Every reducer gains. It must be cheap to keep an earlier state, which the state tree gives |
| Nothing runs before it is ordered | **No.** A page must show an edit at once, offline too. Its reducer runs on arrival |
| Signatures checked once, on threads, natively | Yes |
| One signature a fact | Already so. Writes made together share one |
| Bytes instead of hex | Yes, for every program that carries keys or signatures |
| Signatures and certificates dropped after a time | Yes. A page starts from a checkpoint and never reads them again |
| Closings as batches of the same chain | Yes, for domains in the order of their authors. There a closing still waits for what is on its way. A quiet page signs nothing |

So the ledger is no special path. It is a page with an orderer whose program does not need to run early.

## 13. Order of work

| | What | Needs | Gain |
| :-- | :-- | :-- | :-- |
| 1 | The settled state no longer folded a second time; signatures checked on threads, once | Nothing | A page and a ledger gain at once |
| 2 | The kernel in Rust, payments as bytes, the key in the account | The state tree | Most of the cost of a payment |
| 3 | For ledgers under a committee: the authority in the sequence, forced inclusion (spec 10), one chain, `authorityMs` gone, the step | Chronolog's header with `step`, and its code for steps. The larger part: everything Chronolog reads "at" a time today (bindings, lanes, key epochs, checkpoints, links to other logs) gets a place, height and index | A second of latency, closings, the rules about cuts |
| 4 | Payments run once ordered, with holds before; the payer's signature admits | 2 and 3 | The last double work |
| 5 | Signatures and certificates kept for a time | 3 | Storage |
| 6 | Proofs for followers | The study | Followers and newcomers do almost nothing |

Nothing old is read by the new form, and no ledger made before is opened by it.

## 14. Settings and their defaults

These hold until the owner says otherwise.

| Setting | Default |
| :-- | :-- |
| Who may name another orderer | An owner: any two of three keys, or one after the wait. Several parties: more than two thirds of the accounts. Shown clearly to whoever opens the ledger |
| Waiting time, for one key alone and for how far devices go back by themselves | 7 days |
| How long what pays out by itself waits | An hour |
| How long payment signatures are kept | A set time, longer than the time to object. Archives are optional |
| Who may enter a payment | Whoever holds the account, with a valid payment. A log's policy can require a member |

## 15. What was agreed, and with whom

- **Proofs** (spec 08): the batch and its one `now`; entries that name signatures apart from content; the state before the batch; one proof over several batches; no proof in a header; members of the committee run every batch themselves.
- **Decided by the lead**: one chain and one set of signers a log. A domain that needs others is its own log.
- **Proven logs**: that chain; the salted map of domains; `through` for each domain; one line of history a batch. The key `authority` in a domain's state goes, since the header names both.
- **Sequence format**: the authority judged at its place, the list instead of the flat hash. The rules of the recovery went for the step.
