# How a ledger that is in use changes its program

Status: design for review, 23 December 2026. Nothing here is built. It belongs in the first release that pages keep real ledgers with.

It rests on [11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md): the ledger's rules are a WebAssembly module, which is content of the log, and its state is a root.

## 1. The problem

A ledger's binding names the hash of its program. A replica today refuses every ledger that names another program than the one its own code brings (`LEDGER_PROGRAM_UNSUPPORTED`), and it judges every binding the ledger ever had, not only the last (`registrationRefusal`, `packages/runtime/src/ledger-session.ts`). So the first new version of the rules makes every existing ledger unreadable for whoever has it, and rebinding does not help. That is no way to keep somebody's money.

## 2. The rule

1. **Each stretch of the log runs with the program bound for it.** The replica takes the module from the log. It brings no rules of its own, so it has nothing to compare them with, and there is one way to run a ledger, not one for each version.
2. **The state goes over as it is.** A new program starts from the root the one before it left. Nothing is issued again, and no transaction runs twice.
3. **What is final stays.** A transaction keeps the outcome it had under the program it was ordered under.
4. **Nobody changes the rules overnight.** A change is announced in the log and takes effect after a waiting time, which the ledger's genesis sets (§4).

## 3. Who may change it

The log's authority, as for everything else: the owner, or more than two thirds of the voters where there are voters (`packages/runtime/src/voters.ts`; `bind` is among what only they may do together). There is no list of approved programs signed by somebody, since whoever held that key would stand above every ledger.

**What a holder has to know.** *Whoever can change the program can change what your money is worth.* Two thirds of the voters can bind rules that give everything to one of them, and an owner alone can do so in a ledger without voters. No mechanism in the rules prevents that, because it is the rules that change. What protects a holder is:

- who the voters are, which everybody in the log can see;
- the waiting time, in which a holder can leave;
- `seal`: the authority can give up the right to change the program for good. Then nobody can mend a fault in it either.

An interface says which of these a ledger has: who can change the rules, how long before, or that nobody can.

## 4. The waiting time

- The domain's record names `noticeMs`. It is set where the domain is made. It may be 0, which is right for points among friends, and then an interface says that the rules can change at once.
- An accepted change has an **effective time**: the time of the fact that completed it, plus `noticeMs`. Until then the program before it runs, and the waiting change is part of what everybody sees of the ledger: which program, which config, from when.
- **The waiting time covers itself.** A change that shortens `noticeMs` waits for the old `noticeMs`. So does a change of the voters' number or of who has `bind`, or two thirds could first make themselves one and then change the program at once.
- One change waits at a time. Another accepted change replaces it, and its waiting time starts anew. It can be withdrawn by whoever could have made it.
- In a log with an agreed order, the first batch whose time is at or after the effective time is the first to run with the new program. In authored order it is the first fact at or after it. So all replicas switch at the same place.
- **What does not wait:** taking a key out of use (`revokedPrincipals`), since somebody whose key was stolen cannot wait two weeks. This is also a power: the same people can stop a member's key at once. An interface says so.

**There is no quicker way for emergencies.** If a fault in the rules is found, its repair waits too, and the announcement shows the fault to everybody. A way round the waiting time would be the way everybody has to fear. A ledger that would rather have repairs quickly sets a short time and says so.

**Leaving** means paying out or passing on what one holds, under the old rules. That holds only as far as a member's transactions cannot be left out in that time, which is [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3. Until that is built, the waiting time warns people but does not protect them from two thirds who also keep their transactions out.

## 5. Taking over the state

Every module answers one more message, `adopts`, without a state: for which earlier modules, by hash, it can take over, and for each of them one of

| Answer | Meaning |
|---|---|
| `same` | It reads the tables as they are. The root before is the root it starts from |
| `converts` | The layout of the tables changes. It brings the one step that converts them |

A module that is not in the list is not taken over. So no release can leave the question open: a program that says nothing about the one before it cannot follow it.

**The conversion** is a message of its own, `adopt`, with the root before, the config and the key. It asks for nodes as `run` does and answers with the root after.

- It runs once, at the start of the first batch under the new program, before any transaction, and is a step of its own in the ledger's history: its input is the two module hashes and the config. A judge can be shown it like any other step, and the batch signs the roots before and after it.
- It reads and writes whole tables. So it is not bounded by the size of a step ([07-DISPUTES.md](07-DISPUTES.md) §7.2), and on a ledger that vaults check it cannot be shown in one piece. A layout is therefore changed only when nothing else will do. A new table beside the others needs no conversion.
- **It must keep what people have.** For each resource the sum over accounts and objects, the supply, every balance, every object and its owner, every unit and every grant's remainder are the same before and after. The module checks the sums itself and fails otherwise. For each release that converts, Lean proves it of the conversion, or the release does not ship.

**If taking over fails,** because the module does not know the one before it, or because the conversion fails, the change does not take effect: the program before it goes on running, and everybody sees `PROGRAM_NOT_ADOPTED` with the reason. All replicas come to that alike, since it follows from the log alone. Whoever proposes or endorses a change is told beforehand, because their own replica tries it on the present state (`trial`).

## 6. What a transaction was signed for

A person signs after seeing what a transaction does. Under other rules the same bytes may do something else. So **an intent names the rules it was signed for**, as the hash of module and config, in place of the `authorityCutMs` it names today. One that is ordered under other rules is refused (`intent:other_rules`) and changes nothing; the device draws it up again and asks its person again.

Things signed to last, such as an agreement or an offer, rest on contracts in the ledger's `programs` table. **A new version never changes what a contract that is already there decides.** The golden vectors of every released version are run against each later one, and Lean's theorems about the evaluator hold for both. If that ever has to change, contracts of the old kind keep the evaluator they were made for.

## 7. Clients

Replicas follow any program. But a client also shows people their money and what they are about to sign, and for that it has to understand the rules.

- **The package carries a file of the programs it knows** (`programs.json`): for each release the module's hash, the version, what it `adopts`, and which forms of transaction and query it speaks. Every release adds a line, and none is taken out.
- A client that meets a program it does not know goes on folding, so roots and finality stay right. It shows no balances and signs nothing, and says by name that it needs an update (`LEDGER_NEEDS_UPDATE`). It refuses nothing for good: with the update it goes on where it was.
- It says so **before** the change too. The waiting change is in the log, so a page can tell its owner in time that it will need a newer version.
- A client reads through the program's own queries, not by going into its tables. So a new layout does not touch it. What it must know of an older program is only how to write a transaction and a query for it. From the first release on, each client can do that for every program in its file. That is the price of ledgers that last, and these forms should change seldom.
- A program that is in no file, because somebody wrote their own, is folded and shown as unknown. That is no fault of the log, and no client says that such a ledger is genuine.

**What a new client checks at the first binding.** Today every replica builds the genesis state again, so that nobody can start a ledger with value nobody issued. The module does that itself: the binding names a genesis and never a state, and `start` makes the first root from it. A rebind names neither.

## 8. Vaults

A checked vault at home knows the away ledger by its rules ([07-DISPUTES.md](07-DISPUTES.md) §8), and with this spec that means by the module's hash and the config.

- **Judging an old step.** Home has to run the module the away ledger had at that step. The vault names its hash, so the module has to be content of home's log for as long as the vault is open, and whoever opens the vault puts it there. Home's own program then need not contain any other version of the rules, and a home that changes its program loses nothing: the vaults it has go on with the modules they name. That replaces "a home has to keep the old kernel" in §8 there.
- **When the away ledger changes its program,** its vaults do what they do today: they close, by the last state that stood. The waiting time makes that orderly. Everybody sees the change coming, has `noticeMs` to leave under the old rules, and a vault for the new rules can be opened beside the old one. `LedgerSession.propose` keeps refusing such a change unless the caller says it knows (`VAULT_WOULD_CLOSE`).
- **A vault that follows a change by itself** would have to believe the committee about the new rules. Two thirds of it could then name rules that pay the vault out to them, which is the very thing a checked vault is there to prevent. It could be offered to depositors who accept that, with a waiting time longer than an exit takes. It is not part of the first release.

## 9. What this needs of Chronolog

Today a rebind keeps the topic's state and runs the new program from its own position on, and a proposal takes effect at the endorsement that completes it. Missing are:

1. `noticeMs` in the domain's record, the effective time of a change, and the waiting change among what a session shows;
2. a batch that ends before a change takes effect, and a header that names the module each batch ran with;
3. `adopts` and `adopt` in the interface for batch programs, and what a topic does when taking over fails;
4. a judge that runs a module other than the one that asks: a fourth kind of `needs`, answered by the host with the verdict and the fuel it took;
5. keeping the modules of all earlier stretches as content for as long as anybody replays them, and those of open vaults.

None of it is about money, so other programs on a log can use all of it.

## 10. Before it ships

- A ledger is made with version A, used, changed to B with a conversion and then to C without, by voters. A replica that was offline all the time, one that starts from a checkpoint, and one that replays from the genesis come to the same roots.
- The same with a change that is replaced while it waits, one that is withdrawn, one that cannot take over, and a shortened waiting time.
- A payment signed for A and ordered under B is refused by name.
- A client that knows only A folds B, shows no balances and signs nothing.
- An exit begun under A before the change is paid after it.
- In Lean: conversions keep what people have, and no order of changes lets one take effect before its waiting time.
- In TLA+: all replicas switch at the same place, also when the change and the transactions reach them in different orders.

## 11. Open, for review

1. **How long by default?** Proposed: 14 days where there are voters, and 0 where one owner decides alone, since that owner is trusted with everything anyway.
2. **Should `roles` and `sources` wait?** Proposed: yes. They decide who may act for others and whose word counts, which is as good as a rule.
3. **Can the ledger's rules bear a judge that runs another module (§9, 4)?** Its fuel is known beforehand (`CHECKABLE_FUEL`), but it is spent in a second instance.
4. **Is `intent:other_rules` too strict for a change of config only?** It is simple and safe, and the price is that everybody signs again what was under way at that moment.
