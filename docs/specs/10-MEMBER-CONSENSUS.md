# A ledger run by its own members

Status: design for review, 23 December 2026.

| Part | State |
| :-- | :-- |
| Agreement among members (`consensus` in `packages/runtime/src/profiles.ts`, Malachite in Chronolog) | Built |
| Voters govern the log, and no owner alone (`packages/runtime/src/voters.ts`, for `consensus` and `market`) | Built |
| One vote an account, seat keys | Design |
| What the next batch must contain | Design. The counting is proven for any committee (`formal/lean/ChronologLedger/Inclusion.lean`), the rule is checked in small ones (`formal/tla/ForcedInclusion.tla`) |
| Entries ordered while sealed | Design |

It shares the header and the change of seats with [09-LEAST-WORK.md](09-LEAST-WORK.md).

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

## 1. What it is for

The people a ledger belongs to decide its order. Nobody outside is trusted, and nobody inside alone. Membership is controlled, so there is no need for stakes or mining to keep out invented voters. That gives three things an open network does not have:

- **A person can have one vote**, because the log says who is a person here.
- **Room can be shared out by person**, so a flood by one takes nothing from another.
- **Members who cheat are known** and can be put out.

| Who lies or is away, by weight | What still holds |
| :-- | :-- |
| Less than a third | Everything: one order, no entry left out, the ledger goes on |
| A third or more are away or refuse to vote | Nothing false becomes final. Nothing new becomes final either, until they are replaced (section 6) |
| A third or more lie together | Two replicas may settle different things. When they meet, both can prove who signed twice |

No protocol does better than a third when messages may be late for any length of time.

## 2. Who votes, and who decides that

**Built: the voters govern.** Until now the owner of a log could name another committee alone, and so replace the ledger's members or the program itself. In a ledger under `consensus` or `market` the act that binds the ledger also hands the log to its voters. From then on more than two thirds of them must agree to

- another committee, other rules, more or fewer voters (`govern`);
- another program (`bind`);
- who enters the log and who is put out (`admit`), and who may write (`write`);
- banning a member, or withdrawing a payment that is not final (`moderate`);
- freezing any of this for good (`seal`).

Whoever held the right to put out, silence or ban a member alone could stop that member's payments.

One voter proposes, the others endorse, and the one who completes the number puts it into force (`LedgerSession.propose`, `endorse`). `changeVoters` gives the acts for a new set of voters, so that voters, number and committee change together. Several devices of one account count once. The voters are named as device keys, so a host that attests a device of its own for somebody's account adds no voter.

`voters.test.ts` tries each of these as the owner. What is left to the owner alone, and why it stops no payment:

| Left | Why |
| :-- | :-- |
| `read`: roles that only read, or also deliver keys | Who writes keeps `read` through the role that writes. It cannot be gated, since every member needs it for its own name and keys |
| `courier`: starting a key epoch | Only private domains have keys, and the ledger's is not one. A private ledger must first answer how one courier is kept from starting a key and giving it to nobody |
| `anchor`: signing finality | Counts only where a domain names owners as its signers. The ledger and the authority name the members |
| `decide`: vouching for an execution | Lets a replica skip a computation. Replicas of the ledger run every payment themselves |
| Withdrawing an invitation the voters gave | Chronolog judges it without the quorum (Spec 00 §5.1, ask 12). It keeps newcomers out until the voters give another one, and touches no member |
| Its own account and key | It pays like anybody else, and the voters cannot remove the creator's key |

- *A newcomer* joins by an invitation the voters agreed to, and pays (tested). Nobody has to agree again.
- *A flood* is not met by banning, which now takes the voters. A host limits what it takes in per key, and members share out the room by person (section 3).
- *A withdrawal* must not stop a payment at all, whoever signs it (spec 09, section 3). Until Chronolog refuses it (ask 12), the voters together could withdraw one that is not final.

Limits of what is built:

- The number needed can be 64 at most (Chronolog), so a ledger can have 95 voters.
- To admit a newcomer takes the voters too. An invitation they agree to once can admit many. That suits a ledger of people who know each other. **A ledger open to the public** takes spec 09's rule instead, once that is built: a valid payment by the holder of an account enters without its sender belonging to the log. The voters then decide only about voters, rules and programs.
- If too many voters have lost their keys, nobody can change anything, for good. **So a ledger that holds anything real needs the recovery of section 6 first.** An owner who wants to keep that power passes `voters: []`, and then the members must trust the owner.
- The votes that *order* still go by listed keys and weights, and nothing yet makes these the same people as the voters.

**Design: one vote an account.** A person listed with three devices has three votes today.

- **A voter is an account**, with weight 1. Other weights stay possible and are shown.
- **One seat key an account**, named by the person. It can belong to a phone, a computer at home or a rented server. It signs votes only: it spends nothing and changes no roles. It must keep its journal, so it is never on two machines, and a lost journal takes a new key.
- **A change of seats** follows one rule, shared with spec 09 (`formal/tla/SeatChange.tla`, there): it is an entry only with signatures of a quorum of the present committee, of a quorum of the next one, and of every new seat, each saying "we hold the state at height *h*". It acts from the next height.
- **A person who replaces their own seat key** needs one of the devices the account had before, and a wait in which its other devices can object. A sign-in attested by a host is never enough. With every key gone, the voters decide, as for a new member.

What this cannot see: two accounts of one person, or five voters who all rent from one company. Whoever admits voters has to look at that. The page shows who runs each seat, as each voter states it.

## 3. What the next batch must contain

**The gap.** The proposer changes with each height, so one dishonest member delays an entry by a height. But nothing obliges the others to put in what they have seen, and nobody could tell that it was left out on purpose.

**The rule**

1. When a member precommits the batch at height *h*, it also signs the hash of a **list**: entries it has held for a while and that are in no batch up to *h*. The list goes with the vote, and into the member's journal before it is signed.
2. The batch at *h* + 1 names, by hash in its header, the certificate of *h* that its proposer holds. The proposal carries that certificate and its lists.
3. An entry named by members of **more than a third of the weight** of the committee that signed *h* is *demanded*, also when another committee orders *h* + 1. A batch that lacks a demanded entry is invalid, and no honest member votes for it. The next proposer has its turn.

Whether a batch is valid follows from the batch and the chain alone. What else a voter has seen does not matter, so honest members never disagree about a batch for this reason. The certificate's hash is in the header because one digest must have one verdict: otherwise a proposer could send one batch with two certificates, and the members would judge it differently.

**Why a third**

- *Nothing invented is demanded* (`demanded_is_held`). Dishonest members weigh less than a third, so one who named it is honest and has it. A proposer can always fetch it. If a single name were enough, one liar could name something that does not exist, and the ledger would stop.
- *Nothing the honest hold is missed* (`held_is_demanded`). A certificate has more than two thirds of the weight, so more than a third of it is honest, whichever members signed. If it took two thirds to demand an entry, a dishonest proposer could pick a certificate that lacks a name.

**What a person gets.** Once every honest member holds an entry, it is in the batch after the next certificate, whoever proposes. A device therefore sends to several members and not to one, and members pass on what they get.

**What counts as an entry.** Only what every member judges alike, from the entry and the chain up to *h*, can be demanded. Not an entry: a false signature, a repeat, one that has run out at the time of batch *h*, one that names a batch as seen which is not in this chain, a change of seats without its signatures. Everything else is ordered, and refused when it runs if it breaks a rule. *Included* never means *accepted*: the outcome stands beside the entry, for all to see.

**No excuses**

- *A withdrawal* is none (spec 09, section 3).
- *The date.* A batch dated before a demanded entry is invalid. An honest member lists nothing its own clock says is not due. Running out is judged by batch *h*, so a proposer that dates *h* + 1 late cannot drop an entry. It can make it run out, but only within the time a batch may be ahead of the members' clocks (2 s), and the entry then stands in the batch as run out at that time.
- *A full batch.* A list is limited three ways, for the whole log together: in entries, in bytes, and in steps of work, counted by the most each entry may spend. What is demanded is at most three times each limit (`demanded_fit`, for any of the three), and a batch has room for three lists by every measure. Otherwise large or expensive entries could demand a batch that nobody may make, and the ledger would stand still. One entry fits on a list by itself, or it is no entry. Today a batch holds 4,096 entries, so a list can hold 1,024.
- *A flood.* A list holds each person's oldest entry before anybody's second. Let *k* be how many entries of the largest size fit on a list. With no more people than *k* everybody's oldest is on every honest list. With more, turns go round: the accounts of the log in a fixed order, starting at place *h*·*k*. Every member knows that order from the chain, and nobody can choose it. With *n* accounts everybody has a sure place at least once in *n*/*k* heights, rounded up. An open network cannot promise that, since one person there can be a thousand. A ledger open to the public has both: half of a list is for the members' turns, half for the turns of all other accounts, where a flood is held back only by what an account costs.

**When the proposer lacks a demanded entry.** An honest member that named it has it and sends it on request, and members pass on what they get anyway.

- A member lists only what it has held for longer than passing on normally takes, so the others usually have it too.
- The next proposer learns of the lists with the votes and starts fetching then. If it cannot propose in time, the round passes to the next one, as today when a batch waits for its facts. Each round waits longer than the one before, so a slow link costs rounds and not the ledger. A lost round is held against nobody.
- When the committee changes after *h*, the members that signed *h* stay reachable until *h* + 1 is certified: an entry they named may be held by them alone.
- One entry sent late to a single member is not demanded, since it takes more than a third. Liars can name it with that one honest member. That costs a fetch from this member, once, and no payment is lost by it.

**Certificates and restarts**

- Two members may hold different certificates of *h*. The header says which one counts, and a proposal carries it with its lists. A voter without them does not vote yet. Any certificate serves, by `held_is_demanded`.
- Two precommits of one member for the same batch with different lists do not split the ledger, since they vote for the same batch. A certificate counts a member once. It is still a fault that can be shown, and a member that restarts repeats the list from its journal.
- The first batch after the start, or after a recovery, has no certificate before it, and nothing is demanded. A single orderer has no lists.

**What it costs.** No signature and no message more: the list's hash is part of the vote. A certificate grows by 32 bytes a signer. A proposal carries the certificate, about 10 KB with four members. A member lists only what it has held for longer than a batch normally takes, so with honest proposers the lists are empty.

**What it does not do**

- It does not help an entry that reached only some honest members.
- It sets no order within a batch. A proposer still sees an open payment and can put its own first. That is section 4.
- It holds for as long as less than a third lie. Beyond that they can also stop the ledger.

It holds for the authority's acts as well, once they stand in the same order (spec 09, section 3): the removal of a dishonest member cannot be left out either. An act that has gone stale is an entry too, ordered and refused.

## 4. Entries ordered while sealed

Forced inclusion protects an entry whoever sends it. Sealing hides what it says until its place is fixed, so nobody can hold it back for its content or place an entry of their own before it.

1. The sender seals the entry under a fresh key. It splits the key so that shares of more than a third of the weight open it, and seals each share to one voter's ML-KEM key. The entry shows the sender, a hash for each share and an end time.
2. The committee orders the sealed entry like any other.
3. When its batch is certified, each voter publishes its share. More than a third is enough, and the honest ones suffice. Any replica opens the entry and runs it at its place.

**A dishonest sender** may deal shares that do not fit together, so that different replicas open different things. So everything (key, shares, their hashes) is derived from one seed. Whoever has enough shares makes them all again and compares the hashes. If one differs, the entry is refused, and since the hashes are fixed when it is ordered, everybody comes to the same answer whichever shares they used. This is an argument and not a proof yet.

**When the committee changes.** A sealed entry names the committee its shares are sealed to, and is an entry only in a batch which that committee orders. A new seat key makes a new committee. So a sealed entry that was not placed before a change is void, nobody opens it, and the sender's device seals it again for the new one. This is the one case where a demanded entry may be left out of *h* + 1. The old members keep the keys that open shares until *h* + 1 is certified and then delete them, so that a key stolen later opens nothing older.

**Who can open one**

- The sender, and **any members of more than a third of the weight together, as early as they like**. The ledger cannot prevent or see that. It is the same assumption the whole committee rests on.
- After the batch: everybody.
- If voters of two thirds or more withhold their shares, an entry stays shut. Those voters could already stop the ledger.

**What it still shows**: who sent it, when, about how long it is (less if it is padded), and when it runs out.

**The price**

- About 1.2 KB a voter and entry.
- A batch names the state after the one before. So after a batch with sealed entries nobody can vote until its shares are there and opened: one more hop for each such batch, some 50 ms where a hop takes that, and not only for the sealed entries' own results.
- One person could make every batch wait that hop, with good entries as well as with bad ones. So sealed entries are placed only in every *m*-th batch, by height (say one a second), and the batches between never wait. Senders share the room in those batches by the same turns.
- An entry whose shares do not fit together takes up its room and its hop, and everybody sees who sent it. The chain then takes no sealed entry from that account for a set number of heights.
- Acts of the authority are never sealed: they stand first and are judged by their place.

A ledger chooses this for itself. For a household's ledger it is not worth it. For an auction, a vote or a market it is.

## 5. Being there

More than two thirds of the seats must be awake for anything to become final. Phones sleep. So the usual seat is a small process on a machine that stays on. Writing, reading and passing on entries never wait for this.

A committee may have up to 256 members. Its certificate grows with it: about 9 KB with 4, 30 KB with 13, 220 KB with 100. Measured so far are 4 and 7. Beyond some 50 it is better that members choose a smaller committee among themselves for a time.

## 6. When a third is gone or refuses

Then the committee cannot order its own replacement. The people can, by a recovery (spec 09, section 4). *The recovery quorum is more than two thirds of the accounts the authority names for it, each signing with its recovery key. That is never a key that signs batches.* In a ledger run by its members these accounts are the voters themselves, as the state at the recovery's head names them.

- **Taking a seat names both keys**, the seat key and the recovery key, so that the second is there before anything goes wrong. It belongs somewhere else than the machine that votes.
- A recovery key is named and replaced under the same protection as a seat key: by the account's own earlier key after a wait, or by the voters, and never by an attested sign-in.

If a third of the seats have died, all the people are still there. If a third of the *people* refuse, there is no quorum above two thirds either. The rest can go on as a ledger of their own from a head they agree on, and each vault and page chooses which one it follows.

## 7. Order of work

| | What | Where | Needs |
| :-- | :-- | :-- | :-- |
| 1 | The committee as it is, governed by its voters, as the recommended profile | Ledger | Done but for the review |
| 2 | One vote an account, seat keys, the change of seats | Chronolog's authority, ledger profile | Spec 09's change of seats |
| 3 | Lists in votes, the certificate's hash in the header, the rule in the driver | Chronolog, with spec 09's header, so that the format changes once | Version 0.4.0 first |
| 4 | The page shows who votes, who is awake, and entries that were left out | Ledger page | 1 to 3 |
| 5 | Sealed entries | Chronolog and ledger | 3, and a proof of the dealing |

Tests that must exist for 3: a proposer that always leaves out one person's entries; one that dates its batch early; one that sends a batch with a certificate that lacks a name; a liar that names what does not exist; a flood by one person while another pays; a member that restarts between list and vote; a change of committee between *h* and *h* + 1.
