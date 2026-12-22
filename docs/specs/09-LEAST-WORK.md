# From a payment to its finality with the least work

Status: design for review, 22 December 2026. Nothing here is built, and no code follows from it before it is agreed. It says what an ordered ledger has to do for each payment, what of today's work is only a consequence of how it was built, and what Chronolog has to change. What things cost today is in [COSTS.md](COSTS.md).

It builds on Chronolog's designs `PROVEN_LOGS.md` and `STATE_TREE.md` (branch `proven-logs`) and on the study of fast proofs (spec 08, branch `proven-kernel`). The kernel in Rust is taken as given.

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
| An admin's act made offline | Refused as late after the window | Acts when it is ordered |
| A new committee | Rules about cuts, dates and who closes last | Orders from the height after the batch that names it |
| A payment and a removal in one batch | Settled by their dates | The removal comes first, so the payment is refused |
| Signatures a batch, one a member | Votes and a closing | Votes |

The two faults this ledger found in Chronolog, an authority that could not change its own signers and closings that never came under steady writes, were both faults of the second finality. Without it there is nothing to get wrong there.

**What speaks against it, and the answers**

1. *The authority no longer stands apart from the committee.* This is the largest loss. Today other keys can close the authority. So it can replace a committee that is gone, and also one that refuses to go. In one sequence, more than a third of a committee, or a single orderer, can leave its own removal out for ever. What gives this back is a **recovery quorum**, for both cases. It is described below.
2. *The orderers can hold a removal back for a while.* A committee changes its proposer with each height, so one honest proposer is enough. A single orderer can hold back anything, also today where the same key closes the authority. A removal that a member has seen but not ordered yet already counts **against** the removed one in what that member writes, proposes and sends. Seen early, a fact may take rights away and never give any.
3. *Admission.* People join by facts of their own, with an invitation or a link. The orderer takes such a fact as it takes a payment, and checks it before it proposes it. The newcomer waits one batch, where it now waits for a closing.
4. *Dates.* Everything that runs out is compared with the batch's time, or an old date would revive it: payments, roles for a time, invitations, delegations. The payer's clock then decides nothing, and a payment has one `now` with all others of its batch. A proof needs that too. A fact dated after its batch is not ordered yet.
5. *The page's other domains.* **There is one chain for the log, with one set of signers.** A domain that needs other signers becomes a log of its own. That is simpler than chains that refer to each other, and no page uses it otherwise today.
   - A domain *in the order of its authors* (people work offline) asks what the authority was at a date. That is the authority after the last batch dated then or earlier. Its closings stand in the same chain: a batch names the facts of that domain that are decided, by root and count, `through` a time at least `slackMs` before the batch. So **`slackMs` stays there**, where it is of use. A domain that has to wait for a fact keeps its old `through` and holds nobody up.
   - A *private domain* the signers cannot read: they sign its sealed entries and say "no state root". A member who can read it signs the root, as in `PROVEN_LOGS.md`.
   - If the signers stand still, every domain stops becoming final. Writing and reading go on.
6. *Pages nobody orders.* Where only the members' own devices make things final, and none is always there, the authority keeps its closings. So Chronolog has two rules for the authority, and a page that goes from one to the other needs a last cut. That is a real price. It is paid once, in Chronolog.

**The recovery quorum.** Keys named in the genesis, away from the committee. What they sign counts without being ordered.

- It says: this log, the number of the recovery, the committee that ends, a height and the head there, the next committee, the next recovery quorum. No other facts.
- Two recoveries must not both hold. So any two quorums overlap in an honest member (more than two thirds, if members may lie), and each member signs one for each number, written down before it is sent.
- The old committee may have certified a batch more than the quorum knows. A replica that settled it stops there and says so, as with `start` today. No signature prevents that. So the quorum asks the old members first, and publishes its act a while before it counts.
- A quorum that was replaced could still sign a recovery below its replacement. A replica that knows the replacement refuses it. A newcomer with only the genesis cannot know, and needs a head from someone it trusts.
- It can also overrule a committee that is honest and only slow. That is its power, and it should be given knowingly. A ledger may name no such quorum. Then a dead committee is its end, and a committee that will not go stays.

## 4. One fold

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

- The balance shows as "100, 20 of it on the way out". Money coming in shows as *coming*, and can be spent when it is final. With finality in a fraction of a second nobody needs to spend it sooner.
- What the forecast cannot know: a payment from another device of the same account, or an object someone else takes first. Then *sent* becomes *refused*. Today the screen can be wrong in the same cases.
- The settled state is a root and a set of changed nodes. A member that needs the state three batches ago keeps three roots, not three engines.
- Members who sign run the batch after it is certified and before the next vote, because the next header names the resulting state. Payments that touch different accounts can run at the same time. The rest runs in order.
- The tree is hashed once a batch and not once a payment. A dispute about one step needs the root after each payment, though (spec 07). With the new tree that is about 40 small hashes a payment, some microseconds, so the roots between can be made where disputes are used.

## 5. Signatures

**One a payment.** A payment carries two today: its payer's, and that of the member who wrote it into the log. The second says only who carried it. The payer's signature is enough to admit it, if the log's rule says "a valid payment by the holder of an account may enter". That removes 5.3 KB, one signing and one check. Against floods the carrier is limited by its link, and an account by a number of open payments and a smallest balance.

**The payer's key** stands in its account from the first payment on. Later payments leave out its 1,952 bytes.

**Checked once.** The result belongs to the entry (id and signature hash), whoever asks. A vote seen as a frame is not checked again inside a certificate. The signature cache gets by without hashing (0.4.0).

**On threads.** ML-DSA has no cheaper way to check many signatures together that this design could rely on. What works is more threads, and native code: `node:crypto` takes 0.43 ms (median) where our WebAssembly takes 0.7 to 1.4 ms. One thread checks about 2,300 a second. A proof is what truly checks many together.

**A smaller check.** The study of proofs (spec 08) wants payments signed with a hash-based scheme (FORS), because it is far cheaper to prove. It would help members as well: a check is some 210 hashes, far under 0.1 ms, instead of 0.43 ms. The signature is as long (3.3 KB, or 6.5 KB at the strength of ML-DSA-65). The prices are new rules: each key signs once, the account notes the last 64 keys used so that payments may arrive out of order, and a device makes a new set of 256 keys (about 6 s in the background) every 200 to 250 payments, signed with ML-DSA. These figures are that study's, computed and not measured. This design works with either.

**One a member and batch?** With closings gone, a height costs a proposal, and two votes from each member: 9 signatures with 4 members. They already carry everything, since the header names order, authority and state. A protocol with one vote a height exists: each vote also confirms the batch before. It would save half, and cost finality one height later and a new proof of the protocol. At 4 batches a second and 4 members, votes take about 3% of one thread. **So keep the two votes**, and look again when a committee has 50 members or more. With one orderer it is one signature a batch.

## 6. The batch

```
header   height, prev, atMs, domains
domains  domain → { entries, count, through, state before the batch: format and root, or none }
entry    hash of the content, hash of its signatures
```

- `domains` and `entries` are roots in the form of the state tree, with its salt. So one payment can be shown to be in a batch, and someone who is shown one domain sees no ids and no counts of the others. Today the ids are under one flat hash, which takes the whole list.
- The hash of the content is what names a payment. ML-DSA signs with chance, so one content can have several valid signatures. Two entries with one content are one payment, and the first one placed counts. A second one does not enter: a batch that repeats a content, its own or one of an earlier batch within the window, is not valid, and no member votes for it. Older contents have run out. If a dishonest committee orders one all the same, the kernel refuses it as already made, and it changes nothing.
- The authority's facts come first.
- `atMs` is the one `now` of the batch.
- A log that has been quiet for a few seconds gets one more batch, which names its last state. Someone who has to show a result can ask for it at once. A batch without facts of a domain changes nothing in that domain's state. Both hold in Chronolog today, and must hold for each domain by itself.
- The state's own list of its history gets one line a batch and not one a payment: the root of the entries and the root of the outcomes.
- The committee is not in the header. Its id is in what the members sign.
- A proof is not in the header. It comes later, there can be several, and nobody waits for it. It says: the rules lead from the root in header *a* to the root in header *b*+1, over the entries between. One proof can cover many batches, each with its own `now`, for about 10 hashes a batch.

A payment is final with its own batch. That its *result* is certified comes one batch later, because a header names the state before it. Whoever wants to show a balance to outsiders waits for that. The members know it as soon as they have run the batch.

**When a batch is cut:** as soon as the one before is decided and something waits, but no more often than every 250 ms. A payment that comes alone goes at once. There is a limit on the count and one on the bytes. The payments themselves travel ahead of the batch, as now, so the proposer sends only ids.

| Payments/s | Batch | Every | Certificate for each payment (3 signatures) | Payments, each member receives | What limits it |
| --: | --: | :-- | --: | --: | :-- |
| 1 | 1 | payment | 10 KB | 3.5 KB/s | Nothing |
| 100 | 25 | 250 ms | 0.4 KB | 0.35 MB/s | Nothing: about a tenth of one thread's time |
| 10,000 | 2,500 | 250 ms | 4 bytes | 35 MB/s | Signatures: 4 to 5 threads. Running: 0.1 ms a payment at most, or several threads. The network: 280 Mbit/s |

(Computed.) So 10,000 a second is for servers in data centres. For a household or a village none of this matters, and one payment alone must be fast.

## 7. Bytes

| One payment | Today | Then | Once the signature is dropped |
| :-- | --: | --: | --: |
| Payer's signature | 3,309, twice as much in hex | 3,309 | 0 |
| Payer's key | 1,952, twice as much in hex | 0 (in the account) | 0 |
| What it says | 784, twice as much in hex | about 150, a fixed record | about 150 |
| Carrier's key and signature | 5,261 | 0 | 0 |
| Entry and envelope | about 100 | 64 | 64 |
| **Sum** | **17.4 KB** | **3.5 KB** | **0.2 KB** |

One payment a second for a year is 550 GB today, 110 GB then, and 7 GB without signatures.

**The certificates are as heavy.** At one payment a second each batch holds one, and its certificate is 10 KB, or 310 GB a year. They need not stay either: every header names the one before by hash. So the newest certificate vouches for all headers below it, as long as the same committee signed. **Keep** all headers (80 bytes each), the newest certificate, and the one at each change of committee.

**Must everybody keep payment signatures for ever? No.** Once a batch is certified, its members have checked them. They are needed again only by someone who does not take the members' word:

| Who | Needs them for how long |
| :-- | :-- |
| A disputed claim (spec 07) | Until its time to object is over |
| A prover | Until the proof is there |
| A replica that starts at the genesis and believes nobody | For ever, or a proof for every batch |

So each member keeps them for a set time that is longer than the time to object, and the policy names how many archives keep them for good (none, for a log that does not care). Because the entry holds the hash of the signatures, an archive can always show them, and nobody can offer others in their place.

## 8. With a proof for each batch

**Who makes it.** Anyone with the machine. The proof is checked, so its maker needs no trust: a member, a hosted service, the vault's owner. It covers as many batches in a row as are worth it.

| | Without | With a proof |
| :-- | :-- | :-- |
| Members of the committee | Check signatures, run every batch, sign | The same |
| Followers, newcomers, other logs | Run every batch, or take the committee's word | Check a certificate and a proof. Take the changed records and compare the root |
| Storage | Signatures for the set time | Signatures until the proof |

**Why the members still run.** They sign the state after a batch one round later. The proof comes seconds later. A member that signs without having run it can sign a false state. To free members too, the root in a header would have to lag behind the order until its proof is there, and nobody would learn an outcome before that. This is worth a second look only at rates where running the payments is the limit.

**A missing proof stops nobody.** Otherwise whoever proves could stop the ledger. A follower shows "agreed, not proven yet", and after a time it runs the batches itself. So somebody must keep the payments and signatures until the proof is there.

A proof never says that this is the one history. The certificate does. Both are needed.

## 9. Step by step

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

**Time to final** at 50 ms a hop, for a payment that comes alone: to a member, to the proposer, the proposal, two votes and the answer are six hops, 0.3 s. One orderer needs two, 0.1 s. Today `slackMs` alone is 1 s and 0.4 s.

## 10. Attacks

| Simplification | What it opens | Answer | What remains |
| :-- | :-- | :-- | :-- |
| The authority in the sequence | Orderers delay a removal, or the admission of someone they dislike | The proposer changes. A removal that was seen counts at once against the removed | One orderer can censor, as today. More than a third of a committee can |
| | The committee is gone, or keeps itself in power by not ordering its removal | The recovery quorum, if the genesis names one | Whoever holds those keys can split the log or overrule an honest committee. Replicas past that height stop and show it. Without that quorum: nothing |
| | Keys of a former committee, stolen later, rewrite the payments and the authority together. Today that also takes the authority's keys | A reader starts from a head it knows. Recovery keys are kept apart | A newcomer who knows only the genesis |
| | A dead committee also stops the page's other domains from becoming final | A ledger under a committee can be a log of its own beside the page | A choice to make for each page |
| The batch's time is `now` | A proposer dates a batch early or late, to save or kill a payment that runs out | Time only goes up, and members refuse one too far ahead of their clocks (`maxLeadMs`) | About a second of play for the proposer |
| Nothing runs before it is ordered | A shop takes *sent* for paid. The payer sends another payment elsewhere | Only *final* is paid, and the page says so. It takes a fraction of a second | People who do not wait |
| | Amounts set aside for payments that never settle | A hold ends with the payment's own end time, and is only this device's note | |
| No carrier's signature | Floods of valid payments, and of false ones that cost a check each | Limits per link and per account. A link that sends false ones is closed | A check is 0.4 ms of the victim's time |
| Results of checks are kept | A false result is kept, or one check vouches for other bytes | The key is the entry: content and signature hash. A result never leaves the process, except from its own worker threads | |
| Signatures dropped | More than two thirds of the members make up a payment and say its signature is gone | Within the set time anyone can ask to see it, and a claim that cannot show it falls. Archives, or a proof | After that time, a log without archives or proofs rests on its past members |
| Old certificates dropped | A former committee signs a second past with keys it no longer needs | A reader starts from a head it knows. Certificates at each change of committee stay | A newcomer who knows only the genesis, as today |
| Old double signatures can no longer be shown | A liar gets away | Certificates are kept as long as payment signatures | |
| Proofs | An error in the proof system lets a false state through | The certificate is still needed, so the attacker must also own the committee. Members run every batch themselves | For readers who take the proof alone |
| | The one prover stops, or asks for a price | Anyone can prove. Followers run the batches after a time | Weak devices then rest on the committee's word |
| One chain for the log | Its headers show how busy the page is | Counts stand under the root, salted, for each domain by itself | How often a batch is made |

## 11. What helps every page

| Change | Ordinary pages |
| :-- | :-- |
| The authority in one sequence | **Yes, wherever one host signs for the page**, which is the normal case. The host orders joins, roles and key changes with one signature, and a removal acts in a moment instead of after ten minutes. A page whose own devices make things final keeps closings: with nobody always there, there is nobody to order |
| One chain for all domains of a log | Yes. One signature covers them all, and evidence about a right needs one header |
| A state kept once and not folded twice | Yes. Every reducer gains. It must be cheap to keep an earlier state, which the state tree gives |
| Nothing runs before it is ordered | **No.** A page must show an edit at once, offline too. Its reducer runs on arrival |
| Signatures checked once, on threads, natively | Yes |
| One signature a fact | Already so. Writes made together share one |
| Bytes instead of hex | Yes, for every program that carries keys or signatures |
| Signatures and certificates dropped after a time | Yes. A page starts from a checkpoint and never reads them again |
| Closings as batches of the same chain | Yes, for domains in the order of their authors. Their `slackMs` stays. A quiet page signs nothing |

So the ledger is no special path. It is a page with an orderer whose program does not need to run early.

## 12. Order of work

| | What | Needs | Gain |
| :-- | :-- | :-- | :-- |
| 1 | The settled state no longer folded a second time; signatures checked on threads, once | Nothing | A page and a ledger gain at once |
| 2 | The kernel in Rust, payments as bytes, the key in the account | The state tree | Most of the cost of a payment |
| 3 | The authority in the sequence, one chain, `authorityMs` gone, recovery quorum | 0.4.0's header. A model of the change of committee and of recovery | A second of latency, closings, the rules about cuts |
| 4 | Payments run once ordered, with holds before; the payer's signature admits | 2 and 3 | The last double work |
| 5 | Signatures and certificates kept for a time | 3 | Storage |
| 6 | Proofs for followers | The study | Followers and newcomers do almost nothing |

Nothing old is read by the new form, and no ledger made before is opened by it.

## 13. For the owner to decide

1. Whether a ledger must have a recovery quorum, or only may, and who holds its keys. It can replace a dead committee, and it can overrule an honest one.
2. How long payment signatures are kept, and whether a public ledger needs an archive.
3. Whether a payment by anyone who holds an account may enter, or only through a member who answers for it.

## 14. What was agreed, and with whom

- **Proofs** (spec 08): the batch and its one `now`; entries that name signatures apart from content; the state before the batch; one proof over several batches; no proof in a header; members of the committee run every batch themselves.
- **Proven logs**: one chain a log with one set of signers; the salted map of domains; `through` for each domain; one line of history a batch. The key `authority` in a domain's state goes, since the header names both.
- **Sequence format**: the authority judged at its place, the list instead of the flat hash, the rules of the recovery. **Not agreed:** that agent would let domains with other signers keep a chain of their own within the log, so that a dead committee does not stop them, and because a member votes only for facts it holds. This design makes such a domain its own log. The lead decides.
