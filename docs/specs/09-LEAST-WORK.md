# From a payment to its finality with the least work

Status: the agreed direction, 22 December 2026. Nothing here is built. It is for ledgers under a committee first. Ordinary pages follow when the questions in section 4 are answered. It says what an ordered ledger has to do for each payment, what of today's work is only a consequence of how it was built, and what Chronolog has to change. What things cost today is in [COSTS.md](COSTS.md).

It builds on Chronolog's designs `PROVEN_LOGS.md` and `STATE_TREE.md` (branch `proven-logs`) and on the study of fast proofs (spec 08, branch `proven-kernel`). The kernel in Rust is taken as given.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

## 1. In short

- **One sequence for the whole log.** The authority's facts (who belongs, who may do what, who the committee is) are ordered in the same batches as the payments. Then there is one kind of finality. The authority needs no closings of its own, and nothing waits for `slackMs`.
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

**What they are for.** Authority facts are ordered by the time their author states. Someone can always date a fact earlier than facts others already hold. So nobody knows which role counted at 12:00 until signers say "nothing dated before 12:00 is taken any more". That statement is the closing. `slackMs` is the time it leaves for facts on their way. The ledger has to wait for it, because a role taken away a moment ago must count.

An ordered ledger has a better answer to the same question. Whether a role counted is a matter of place: the removal is before the payment in the sequence, or it is not. A committee that agrees on the order of payments can agree on the order of removals with the same signatures.

**The change.** A batch can hold authority facts. They stand first. Every fact is judged by the authority as it is at its own place. The header no longer names an authority cut, and the state root covers the authority too.

| | Today | Then |
| :-- | :-- | :-- |
| Floor under finality | `slackMs`: 1 s, or 0.4 s with one orderer | None |
| A removal acts on | Facts dated after it, once its window closed | Everything after it in the sequence |
| A removed member who backdates | Can, within `slackMs` | Cannot: its fact comes later whatever date it bears |
| An admin's act made offline | Refused as late after the window | Acts when it is ordered, unless what it touches has changed since its author looked. Then it is refused, and the author is asked |
| A right I have seen granted, my clock being slow | May be missing at the date I write | Counts: my fact names the height I saw |
| A new committee | Rules about cuts, dates and who closes last | Orders from the height after the batch that names it |
| A payment and a removal in one batch | Settled by their dates | The removal comes first, so the payment is refused |
| Signatures a batch, one a member | Votes and a closing | Votes |

The two faults this ledger found in Chronolog, an authority that could not change its own signers and closings that never came under steady writes, were both faults of the second finality. Without it there is nothing to get wrong there.

**Every fact names the last batch its author had seen**: recovery number (section 4), height and digest. Two rules rest on it:

- *It stands only above that very batch.* So whatever its author relied on is there when it is judged. No clock is asked. The digest matters, not only the height: dishonest signers who show two people two histories cannot take a payment made in one and place it in the other.
- *An act of the authority can be stale.* Each fact of the authority names what it touches (a person, a role, a key, the policy) and the last change to it that its author had seen. If somebody else has changed it since, the fact is refused, and its author is shown the change and asked again. It names the change and not only a height, because a recovery can give up the very change the author saw. So a removal or a grant made on a plane does not undo days later what was decided meanwhile. What a person did to their own entry does not count as such a change, or they could dodge their removal by it.

**What speaks against it, and the answers**

1. *The authority no longer stands apart from the committee.* This is the largest loss. Today other keys can close the authority. So it can replace a committee that is gone, and also one that refuses to go. In one sequence, more than a third of a committee, or a single orderer, can leave its own removal out for ever. What gives this back is a **recovery quorum**, for both cases (section 4).
2. *The orderers can hold a removal back for a while.* In a committee the proposer changes with each height, and forced inclusion (spec 10) demands what the honest members have held for a while. A single orderer can hold back anything, also today where the same key closes the authority. So a removal that a member has seen, but that is not ordered yet, already counts against the removed one in what the member's device does by itself: what it writes, what it proposes (unless the entry is demanded), to whom it sends. Two limits:
   - It counts only if its author has the right to remove in the **settled** authority. Seen early, a fact may take rights away and never give any.
   - It is **never used to judge what others wrote**, and never changes how a member votes. A vote looks at the chain and at the batch, and at nothing else a member happens to have seen. Otherwise members with different views would refuse each other's batches, and the ledger would stand still.
3. *Admission.* People join by facts of their own, with an invitation or a link. The orderer takes such a fact as it takes a payment, and checks it before it proposes it. The newcomer waits one batch, where it now waits for a closing.
4. *Several authority facts in one batch.* They run in the order the proposer lists them, each judged by the authority the one before it left. If two admins remove each other in one batch, the one listed first stays and the other's removal is refused, because its author is no admin any more. So the proposer picks the winner when both arrive within one interval. A fixed rule would take nothing from it: it could put one of the two into the next batch instead. And an order by hash would hand the choice to the authors, who can try hashes until one is low. The authority's own rules see to it that the last admin cannot be removed.
5. *Dates.* Everything that runs out is compared with the batch's time, or an old date would revive it: payments, roles for a time, invitations, delegations. The payer's clock then decides nothing, and a payment has one `now` with all others of its batch. A proof needs that too. A fact dated after its batch is not ordered yet.
6. *The page's other domains.* **There is one chain for the log, with one set of signers.** A domain that needs other signers is a log of its own, tied in by answers with evidence (`PROVEN_LOGS.md`). So a ledger under a committee stands beside a page and never inside it. A dead committee stops only its ledger, and no signer has to hold what belongs to others.
   - A domain *in the order of its authors* (people work offline) asks what the authority was at a date. That is the authority after the last batch dated then or earlier. Its closings stand in the same chain: a batch names the facts of that domain that are decided, by root and count, `through` a time at least `slackMs` before the batch. So **`slackMs` stays there**, where it is of use. A domain that has to wait for a fact keeps its old `through`. No member votes against a batch because a fact is missing from it, or one late fact shown to one member could stop every domain. A proposer can therefore leave a fact out. But facts are listed as they arrive, and each proposer within `slackMs` can list it, so one honest one is enough. (Forced inclusion, spec 10, covers ordered domains only.) An unlisted fact is therefore always a reason to make a batch, also in a quiet log.
   - A *private domain* the signers cannot read: they sign its sealed entries and say "no state root". For this the envelope shows its date and is signed by its sender. So the signers can check date, sender and repeats, and nothing about the content. Readers drop an entry whose content bears another date. The price: such signers learn who writes when, and today's envelopes can hide the time. Chronolog has no such orderer today: one that cannot read orders nothing. A member who can read it signs the root, as in `PROVEN_LOGS.md`.
   - If the signers stand still, every domain stops becoming final. Writing and reading go on.
7. *Withdrawals.* A moderator can withdraw a fact today, and the fold then runs as if it had never been. In an ordered domain that would let one person stop a payment for good before it is final, and afterwards change a state that others have signed.
   - **In an ordered domain a withdrawal stops nothing**, whoever signs it and whether the entry is ordered yet or not. What may enter depends on the entry and the chain alone, so that every member sees it alike. A withdrawal some have seen and others have not is no reason to leave an entry out, to vote against a batch, or to refuse a demanded entry (spec 10). It would not help to order it first either: the authority's facts lead their batch, so it could be slipped in before the very payment it is aimed at.
   - What it can do there is hide a text from the screen, such as the note on a payment. In a ledger run by its members that takes the voters. The entry, its outcome and the state stay as they are. This needs an act of its own, one that changes no state. Chronolog has none yet: its `withdraw` changes what is folded. So `withdraw` is to be refused there, and until the new act exists a note stays visible.
   - Whoever must be stopped loses the right to write, by the voters and from that place on. A payment that has run is undone by another payment. A payer who regrets a payment lets it run out, if it was not ordered before.
   - In a domain in the order of its authors a withdrawal acts at its own place: what no batch has closed yet does not enter. For the rest it hides the text, and undoing the effect is a new fact. Pages with moderation will notice this.
8. *A new committee that cannot act.* A mistyped key, or members who are offline or lack the state, and the chain stands still after the change. So a change of signers is an entry only with signatures that are a quorum of the present committee **and** of the next one, and with that of every seat that is new. Each signs with its seat key: "we hold the state at height *h*". A mistyped key therefore cannot end the log, and nobody can bring in friends as voters without the voters. The start of a recovery needs a quorum of the next committee and every new seat.
9. *Pages nobody orders.* Where only the members' own devices make things final, and none is always there, the authority keeps its closings. So Chronolog has two rules for the authority, and a page that goes from one to the other needs a last cut. That is a real price. It is paid once, in Chronolog.

## 4. Recovery: when the signers are gone, or will not go

### A ledger under a committee or one orderer

**Who.** The recovery quorum is more than two thirds of the accounts the authority names for it, each signing with its recovery key. That is never a key that signs batches. In a ledger run by its members (spec 10) these accounts are the voters themselves. Another ledger can name others in its genesis, and change them later. Taking a seat names the recovery key too, and that key is replaced only as a seat key is. A ledger may do without a recovery quorum. Whoever opens it is shown whether there is one and whose keys it has. Without one, a dead committee is the end of the ledger, and a committee that will not go stays.

**A single orderer needs one most.** If it alone also closes the authority and its key is lost, nothing turns final any more, and so neither does a change of the orderer. So there two of three close the authority: the orderer, a second machine, and a key the owner keeps offline. That runs without the owner, and survives the loss of any one of them (tested in Chronolog). Recovery is still needed for a stolen key, and because an ordinary change waits. The same two acts help there. The quorum is then accounts the owner names, best several people or devices kept apart, since more than two thirds of them have to sign. One account alone is allowed, and shown as what it is. A ledger under one orderer is therefore made with a recovery quorum, unless its maker says expressly that it is to have none. Recovery is the one way to other signers that does not wait out `noticeMs` ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §4).

**How.** Two acts, signed by the quorum. They are not ordered.

1. **End.** "The signers of this log are ended. This is recovery number *n*." Honest old signers stop. A replica that has seen it takes no further batch of theirs. Everybody who holds a certified batch tells the quorum the highest one.
2. **Start.** It names number *n*, the height *H* and head to go on from, the whole next policy (signers and weights, times, state format, verifier). It names such a place for every ordered domain, and one for the authority if those who close it are gone too. **It does not name the next recovery quorum:** that is changed only by an ordinary act with its waiting time, or two thirds could hand on their power without anybody being warned. A change of who orders that was still waiting falls away, since it could put a stolen key back in. The head is the highest certified one that was reported. The new signers have signed below it that they hold the state at *H*.

**When it counts.** From the first batch of the new signers. That batch stands at height *H* + 1 and names the start act as the one before it. So the recovery has a place in the chain, every later header rests on it, and nobody can hide it. No replica measures a waiting time. The keys of the quorum leave some time between end and start, an hour by default, so that heads can be reported. That is their own duty, and no rule for others.

**Rules**

- *Order.* Of two points in the chain the one with the higher recovery number is later, then the one with the greater height. The number stands in the header.
- *Which quorum counts.* The one the state at *H* names. One named in a batch that is given up does not count.
- *How far back.* Never below the head of the recovery before. So repeated recoveries do not reach further than one.
- *Two at once.* Any two quorums overlap in an honest key (more than two thirds). Each key signs one end and one start for each number, and stores it before it is sent. Two different starts with one number prove that the quorum lied, and every replica stops.
- *Facts that saw what is given up.* A fact that names a height above *H* under the old number counts as having seen *H*. If it relied on something that was given up, it may be refused, and its author makes it anew.

**A signer that outruns the recovery.** Dishonest signers can go on making batches. Every replica that has not seen the end follows them past *H*. What then?

| | Such replicas stop | Such replicas go back to *H* |
| :-- | :-- | :-- |
| Someone paid above *H* | Is not paid in the ledger the others use. Sees it, with the old certificate as evidence | The same |
| Everybody else past *H* | Stands still until each person has decided. So dishonest signers can stop the whole ledger just when recovery is needed | Goes on |
| If the recovery quorum is dishonest | It can stop the ledger. It takes nothing from replicas that are up to date | It can take back what was final |

Stopping saves nobody's money. It only keeps a replica from going on without being asked. **Recommendation: go back, but no further than a set span**, an hour by default, measured in two ways: by the dates of its own batches that it would give up, and by how long the replica itself has held them. It goes back if either is within the span. By the dates alone, a thief could date one batch hours after the last one, and every replica would stop instead of going back. They are counted from the last batch the two chains share, which can lie below *H* if dishonest signers forked the chain. The dates are in the chain, so no clock is asked. A replica that would have to go back further stops and asks its person.

**What happens to payments that are given up.** The replica sends them to the new signers again. They still carry the payer's signature, so most enter with the same outcome. An entry its sender had sealed for the old committee (spec 10) is void, and is sealed anew. One is lost if its payer has meanwhile spent the money otherwise in the new chain, or if its end time has passed. The person sees "Given up by recovery 1: 20 from Ada", with the old certificate kept. Whatever acts by itself on what is final (paying out, handing over goods, answers to other logs, vaults) stops at the end act and waits for a person if something was given up.

**What `final` means, then**

- **Final**, as soon as it is certified and no end is known. Enough for a coffee.
- **Final, out of a recovery's reach**, once the chain's last batch is dated more than the set span after it. Up-to-date replicas do not go back that far. A shop waits for this with large sums. Vaults and other logs do by default.
- **Held up by a recovery**: a batch of the old signers, once the end is known.

**What a person sees who was paid.** Ada's 20 arrive at 14:00 and show as final. For the next hour the line beside them reads "A recovery could still take this back until about 15:00", with a link to whose keys those are. It goes away with the first batch dated after 15:00. In a quiet ledger that can be later, because the chain's dates count and not the clock on the wall.

So a payment can be final and still go away for up to an hour, **but only if the recovery quorum acts**. Neither the payer, nor the signers, nor an outage can do it alone. If it happens, the line does not vanish. It turns to "Given up by recovery 1", then to "Final" again if the payment enters the new chain, or to "Not paid after all: Ada's account held too little there", with the old certificate as evidence. The balance follows at the same moment, and the page says so before anything else is shown.

A ledger without a recovery quorum has only the first step, and nothing takes it back.

**An end without a start must not stop a ledger for good.** Otherwise the holders of the recovery keys could freeze everybody's money. Either the end lapses after a day, or it is only a notice and the start alone has an effect. Which of the two is being checked.

**Hearing of it.** Nobody can hide a recovery from a replica that sees a batch of the new signers. A host that is a replica's only source could still hide it. So up to four addresses outside the host are named together with the quorum, and a replica asks there once a day.

**In numbers**, at 3 payments a second and a span of an hour (computed):

| | What can be lost |
| :-- | :-- |
| The committee dies, the quorum is honest | About an hour's standstill, and only payments no reachable replica holds |
| The signers are dishonest, the quorum is honest | Payments above *H* seen by those kept from the end act. At most an hour of them, 10,800, before such a replica would stop instead |
| The quorum is dishonest | The last hour, 10,800 payments, for replicas that are up to date. Payers can spend that money again. Going a day back gives up 259,200 payments. Up-to-date replicas then stop, but whoever comes new or was behind follows |

The quorum can never forge a payment, since it has no payer's key.

**Who gets a stopped replica going again.** Its person. It shows the payments that stand in its chain and not in the new one, or with another outcome, with their amounts. The person accepts the new chain, or keeps the old one, which nobody continues.

**The attack in short.** Whoever holds the recovery keys can take back an hour, stop a ledger, and cheat those who come new. So more than two thirds of the holders must agree, and they should be people who gain nothing by it together. A ledger whose members would rather lose it than give anyone that power names none.

### A page and its host (open, not to be built yet)

One host orders the page, and the owner wants to leave. If the host helps, the change is ordered like any other fact. If it is silent or goes on signing, the two acts above would do it, and readers past *H* must go back by themselves: stopping would leave the page to the old host. So on a page `final` means "unless the owner recovers", and vaults and other logs may not take it for more.

Writes the old host certified above *H* are still signed by their authors. Whoever holds them sends them to the new host, where they get a new place. Closings above *H* are void. Files only the old host had are lost unless somebody has a copy.

Questions to answer first:

1. **Who is the quorum?** Keys fixed in the genesis get lost, are stolen, or belong to a former owner. A proposal: a majority of the owner *accounts* in the authority's state at *H*, never keys the host keeps for them, with a wait and a right to object that are counted in batches of the new chain.
2. **How do people hear of it?** The old host also carries the news and the page's address. A recovery saves the data and the rights. It does not move the people.
3. **Browsers lose their storage.** Then a device can sign one number twice without knowing it.
4. **Joining, installing an app and new reading keys while offline.** Pages have a provisional authority for this today. Judged only by place, such steps wait for the host.
5. **Logs nobody orders** keep their closings. How does a page go from one form to the other?

**Checked by a model.** `formal/tla/SequencedAuthority.tla` goes through every order of events within small bounds. It corrected two rules of this section: the span is counted from where the chains part, and an act of the authority names the change it saw and not a height. Eight faults, each a rule left out, are all caught. `SeatChange.tla` does the same for who signs a change of seats.

| Run | Old committee | Batches | Recoveries | Recovery keys | Readers | Facts | States |
| :-- | :-- | --: | --: | :-- | --: | :-- | --: |
| `SequencedAuthority` | honest | 3 | 0 | – | 2 | grant, removal, two changes of signers, payment | 240,046 |
| `-honest` | honest | 2 | 1, to either of two committees | 4, one dishonest | 2 | payment | 122,549 |
| `-outrun` | dishonest, forks | 3 | 1 | 4, one dishonest | 2 | payment | 203,497 |
| `-twice` | dishonest, cannot fork: there is nothing to put in | 3 | 2 | 1, honest | 2 | none | 126,645 |
| `-twicefork` | dishonest, forks | 3 | 2 | 1, honest | 1 | payment | 81,354 |

A batch holds one fact at most, and a replica goes back by itself at most one batch.

**What no run covers**

- Two readers, two recoveries and forks together. That run was still growing after more than a million states.
- Two recoveries in a row with a dishonest recovery key among several, and a recovery quorum that is dishonest as a whole.
- More than three batches, two recoveries or two readers, and batches with several facts.
- A change of the recovery quorum itself. Forced inclusion (spec 10 has a model of its own) and closings of other domains.
- Withdrawals. By the rule above no step of an ordered domain looks at one, so there is nothing to go through. The code has to be tested for it.
- How a committee agrees inside itself: that is taken as given.
- Whether the ledger always gets going again. The model shows that nothing wrong happens, not that something happens.

## 5. One fold

**Why 1.5 to 2.1 today.** Two reasons, and the order is the smaller one. Chronolog keeps two states of a domain, the settled one and the one on the screen. When a batch settles while newer payments are already on the screen, the settled state is folded forward by itself, and the same payments run a second time (`log-session.ts`, where the final prefix is "folded on from the last one"). That is why even a single writer has 1.8. Only the rest comes from members who saw payments in different orders.

**Then: nothing runs before it is ordered.** What a member does when a payment arrives:

1. check its signature, on another thread;
2. look at the settled state: does the account exist, was this payment not made yet, has it not run out;
3. set the amount aside: settled balance, less what is already set aside, covers it. For objects: the version is the current one and nobody else set it aside.

That takes microseconds beside the signature, and changes no state. A contract's predicate can run here against the settled state, as a forecast.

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
- What the forecast cannot know: a payment from another device of the same account, or an object someone else takes first. Then *sent* becomes *refused*. Today the screen can be wrong in the same cases.
- The settled state is a root and a set of changed nodes. A member that needs the state three batches ago keeps three roots, not three engines.
- Members who sign run the batch after it is certified and before the next vote, because the next header names the resulting state. Payments that touch different accounts can run at the same time. The rest runs in order.
- The tree is hashed once a batch and not once a payment. A dispute about one step needs the root after each payment, though (spec 07). With the new tree that is about 40 small hashes a payment, some microseconds, so the roots between can be made where disputes are used.

## 6. Signatures

**One a payment.** A payment carries two today: its payer's, and that of the member who wrote it into the log. The second says only who carried it. The payer's signature is enough to admit it, if the log's rule says "a valid payment by the holder of an account may enter". That removes 5.3 KB, one signing and one check. Against floods the carrier is limited by its link, and an account by a number of open payments and a smallest balance.

**The payer's key** stands in its account from the first payment on. Later payments leave out its 1,952 bytes.

**Checked once.** The result belongs to the entry (id and signature hash), whoever asks. A vote seen as a frame is not checked again inside a certificate. The signature cache gets by without hashing (0.4.0).

**On threads.** ML-DSA has no cheaper way to check many signatures together that this design could rely on. What works is more threads, and native code: `node:crypto` takes 0.43 ms (median) where our WebAssembly takes 0.7 to 1.4 ms. One thread checks about 2,300 a second. A proof is what truly checks many together.

**A smaller check.** The study of proofs (spec 08) wants payments signed with a hash-based scheme (FORS), because it is far cheaper to prove. It would help members as well: a check is some 210 hashes, far under 0.1 ms, instead of 0.43 ms. The signature is as long (3.3 KB, or 6.5 KB at the strength of ML-DSA-65). The prices are new rules: each key signs once, the account notes the last 64 keys used so that payments may arrive out of order, and a device makes a new set of 256 keys (about 6 s in the background) every 200 to 250 payments, signed with ML-DSA. These figures are that study's, computed and not measured. This design works with either.

**One a member and batch?** With closings gone, a height costs a proposal, and two votes from each member: 9 signatures with 4 members. They already carry everything, since the header names order, authority and state. A protocol with one vote a height exists: each vote also confirms the batch before. It would save half, and cost finality one height later and a new proof of the protocol. At 4 batches a second and 4 members, votes take about 3% of one thread. **So keep the two votes**, and look again when a committee has 50 members or more. With one orderer it is one signature a batch.

## 7. The batch

```
header   recovery number, height, prev, atMs, certificate of the batch before, domains
domains  domain → { entries, count, through, state before the batch: format and root, or none }
entry    hash of the content, hash of its signatures
```

- `domains` and `entries` are roots in the form of the state tree, with its salt. So one payment can be shown to be in a batch, and someone who is shown one domain sees no ids and no counts of the others. Today the ids are under one flat hash, which takes the whole list.
- The hash of the content is what names a payment. ML-DSA signs with chance, so one content can have several valid signatures. Two entries with one content are one payment, and the first one placed counts. No member votes for a batch that repeats one. If a repeat is certified all the same, every replica skips it: it changes nothing, and nobody stops over it. To know repeats, the state of a domain holds the contents of its window, and so does a checkpoint. Old contents leave it only in a batch that has facts of the domain, or a quiet log would change its state by itself. Where the payer's next key number already makes a repeat fail, a ledger needs no such list. What is older than the window does not enter. The authority has no window. Its facts are few, so their contents stay in its state for good, and an act made offline can still enter weeks later, if it is not stale.
- The authority's facts come first.
- The hash of the certificate before stands in the header because of forced inclusion (spec 10): each vote carries a list of entries that have waited too long, and a batch that lacks what more than a third of the weight has listed is not valid. The lists are weighed by the committee that signed that certificate, also when the next one is another. So after a change the old members stay reachable until the first batch of the new ones is certified: they may be the only ones who hold a demanded entry. The first batch after a recovery has no certificate before it, and owes nothing. With one orderer there are no lists.
- A member has one list for the whole log, limited in the same three ways. The room kept for demanded entries is shared by all ordered domains. Domains in the order of their authors are not in it. Whether an entry has run out is judged at the batch its list belongs to.
- `atMs` is the one `now` of the batch.
- A log that has been quiet for a few seconds gets one more batch, which names its last state. Someone who has to show a result can ask for it at once. A batch without facts of a domain changes nothing in that domain's state. Both hold in Chronolog today, and must hold for each domain by itself.
- The state's own list of its history gets one line a batch and not one a payment: the root of the entries and the root of the outcomes.
- The committee is not in the header. Its id is in what the members sign. The id covers the height of the batch that named it, or the number of the recovery.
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

A proof never says that this is the one history. The certificate does. Both are needed.

## 10. Step by step

Today is one member of four at 3 payments a second, batches of 1.8, 167–174 ms of CPU a payment. The shares are from the profile, and signing inside a closing counts in both lines. "Then" is an **estimate** for the same rate and batch, from 0.43 ms a check and 1.9 ms a signature (`node:crypto`, medians), and 0.1 to 0.2 ms to run a payment in Rust.

| Step | Today | Then | What must be built |
| :-- | --: | --: | :-- |
| Run the payment | 80–85 ms, 1.9–2.1 folds | 0.1–0.2 ms, one | The kernel in Rust. Folding only what is ordered. States kept as roots |
| Set the amount aside | – (part of the fold) | about 0.01 ms | Holds beside the settled state, for accounts and objects |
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

**Time to final** at 50 ms a hop, for a payment that comes alone: to a member, to the proposer, the proposal, two votes and the answer are six hops, 0.3 s. One orderer needs two, 0.1 s. Today `slackMs` alone is 1 s and 0.4 s.

## 11. Attacks

| Simplification | What it opens | Answer | What remains |
| :-- | :-- | :-- | :-- |
| The authority in the sequence | Orderers delay a removal, or the admission of someone they dislike | The proposer changes. A removal that was seen counts at once against the removed | One orderer can censor, as today. More than a third of a committee can |
| | The committee is gone, or keeps itself in power by not ordering its removal | Forced inclusion, while less than a third lie. Beyond that the recovery quorum | A ledger without one: nothing. Its keys can stop and split the log (section 4). Where the voters are the quorum, it cannot act once a third of the people refuse |
| | Keys of a former committee, stolen later, rewrite the payments and the authority together. Today that also takes the authority's keys | A reader starts from a head it knows. Recovery keys are kept apart | A newcomer who knows only the genesis |
| | A proposer chooses which of two admins stays | Only when both act within one interval | As with any order |
| | The authority's facts stand first. So a proposer can hold a removal until a batch that carries a payment of the removed one, and kill it | Any payment not final yet can be refused. The proposer changes | The proposer picks whose payment it is |
| A stale act is refused | Two admins who work together keep changing an entry, so that a removal of one is always stale | The person's own changes do not count. The author looks again and signs at once | A race, while there are such admins |
| Recovery | A dishonest quorum takes back payments | At most the set span on replicas that are up to date, and more than two thirds must agree | An hour of payments. Newcomers follow it further |
| | Dishonest signers outrun it | Replicas that know the end take no more of theirs. The others go back | Who was kept from the end act and did not wait |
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
| The authority in one sequence | **Later, where one host signs for the page.** Then joins, roles and key changes need one signature. In ordered domains a removal acts in a moment. In a domain in the order of its authors the removed one can still date a write before the removal, until `slackMs` has passed. The questions in section 4 come first |
| One chain for all domains of a log | Yes. One signature covers them all, and evidence about a right needs one header |
| A state kept once and not folded twice | Yes. Every reducer gains. It must be cheap to keep an earlier state, which the state tree gives |
| Nothing runs before it is ordered | **No.** A page must show an edit at once, offline too. Its reducer runs on arrival |
| Signatures checked once, on threads, natively | Yes |
| One signature a fact | Already so. Writes made together share one |
| Bytes instead of hex | Yes, for every program that carries keys or signatures |
| Signatures and certificates dropped after a time | Yes. A page starts from a checkpoint and never reads them again |
| Closings as batches of the same chain | Yes, for domains in the order of their authors. Their `slackMs` stays. A quiet page signs nothing |

So the ledger is no special path. It is a page with an orderer whose program does not need to run early.

## 13. Order of work

| | What | Needs | Gain |
| :-- | :-- | :-- | :-- |
| 1 | The settled state no longer folded a second time; signatures checked on threads, once | Nothing | A page and a ledger gain at once |
| 2 | The kernel in Rust, payments as bytes, the key in the account | The state tree | Most of the cost of a payment |
| 3 | For ledgers under a committee: the authority in the sequence, forced inclusion (spec 10), one chain, `authorityMs` gone, recovery quorum | 0.4.0's header. A model of the change of committee and of recovery. The larger part: everything Chronolog reads "at" a time today (bindings, lanes, key epochs, checkpoints, links to other logs) gets a place, height and index | A second of latency, closings, the rules about cuts |
| 4 | Payments run once ordered, with holds before; the payer's signature admits | 2 and 3 | The last double work |
| 5 | Signatures and certificates kept for a time | 3 | Storage |
| 6 | Proofs for followers | The study | Followers and newcomers do almost nothing |

Nothing old is read by the new form, and no ledger made before is opened by it.

## 14. Settings and their defaults

These hold until the owner says otherwise.

| Setting | Default |
| :-- | :-- |
| Recovery quorum | A ledger run by its members: the voters. Any other: none unless named. Shown clearly to whoever opens the ledger. For pages it is to be the default, see section 4 |
| Time the quorum leaves between end and start | An hour |
| How far replicas go back by themselves | An hour, by the dates in the chain |
| How long payment signatures are kept | A set time, longer than the time to object. Archives are optional |
| Who may enter a payment | Whoever holds the account, with a valid payment. A log's policy can require a member |

## 15. What was agreed, and with whom

- **Proofs** (spec 08): the batch and its one `now`; entries that name signatures apart from content; the state before the batch; one proof over several batches; no proof in a header; members of the committee run every batch themselves.
- **Decided by the lead**: one chain and one set of signers a log. A domain that needs others is its own log.
- **Proven logs**: that chain; the salted map of domains; `through` for each domain; one line of history a batch. The key `authority` in a domain's state goes, since the header names both.
- **Sequence format**: the authority judged at its place, the list instead of the flat hash, the rules of the recovery.
