# Laws about code

Status: design, by reasoning. What is said about Chronolog and Rattle today was read in their code and documents on 23 December 2026. Nothing here is built, modelled or proved. Two trials build against this page, one in Rattle and one in Rust with Lean. What they show wrong is corrected here.

It belongs beside [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) and changes what a guard is there. Spec 16 (being written) says who may change code and laws. How builds run on the log is Chronolog's (`docs/DERIVATIONS.md`).

## 1. What it is for

People and their agents submit programs that use things others use too: a pot, a market, an account, an allowance of computing time. Nobody can read all those programs. **So the thing itself says what must be true of every program that uses it, and the log builds only what is proved to keep to that.**

The laws speak about the program and not only about what it just did. That says much more than a check after each step could:

| A law about | Example |
|---|---|
| every run | no share is ever paid twice, whatever is entered |
| two runs compared | it does not matter who made a bid: if two people exchange their bids, they exchange what they get; a sealed bid shows in nothing before Friday |
| what it costs | never more than 50,000 units, and it always ends |
| the code itself | it reads no other bids, and calls nothing but these four operations |

The second and the fourth cannot be seen in any single run. For the second that is proved: a rule that gives the first seat a better price does in every single run exactly what one of two honest rules would do.

*What the two languages can say today* (from the trial, for Rattle read and not run): every run, two runs compared, and that a program ends, both. **How much it costs, neither.** Until one can, the program's own meter bounds that. "It reads no other bids" is best had by not showing them to it. "It calls only these" has to be added to Rattle.

**What a program writes to a shared resource counts as something it says.** One program draws 60 from a budget of 100 if my note is above 100, and shows nothing. Another tells whether 50 are left. Neither gives the note away by its answers, and together they do. So a law such as "my note shows in nothing" also covers the shared rows. If each program alone keeps it that way, all of them together do (proved, in the same file).

## 2. A resource and its laws

**A resource is a topic with an interface.** It is a contract's account, a currency or an allowance. The interface has

- **types nobody else can make or copy,** such as a share or a ticket;
- **operations,** each with what it *requires* and what it *guarantees*;
- **laws about every program that uses it,** as in section 1.

A program names the resources it uses. What they guarantee it may assume, and what they require it has to prove, with the laws. Each of these has one sentence for people, shown before anybody puts something in.

**Only the resource's own code writes its rows.** A program calls its operations and gets answers. The two run apart from each other, as separate modules, so a program cannot reach round the interface.

**For each requirement the resource says which it is:**

- *checked:* the operation looks for itself each time. Any program may call it, proved or not.
- *proved:* the operation relies on it. Only admitted programs may call it (section 3).

If an author cannot prove something, they often put a check in the program, and then it can be proved. **That works for laws that say "never".** Where a law says "always answers" or "alike for all", the check's "no" can itself break it. There the law names an answer to fall back on, or the program is not shown what it must not use.

**A resource that several programs use says what each may do to it.** Every program is proved against that, and against no other program. Its author shows two things: *my step keeps my law and does only what I am allowed*, and *my law still holds whatever the others are allowed to do*. Then any number of programs keep all their laws, in any order (proved in Lean, `Together.lean`, branch `laws-trials`).

- *For "never", a total that is kept is enough:* "never more than 100 in all" is looked at each time.
- *For "always", each needs a part of its own:* what is set aside for the rent, or a share fixed at the beginning. A total that others may use up promises nobody anything.
- *If a program only reads another's row,* it is proved for every value that the other's law allows. A lender goes by an exchange's price. The exchange says "it moves by at most a tenth a day", and the lender says "covered for two days at any price that allows". Lending 80 percent of the pledge keeps that, 85 does not. Whether the price is true, no law shows.
- *A promise counts in full* unless those it is made to agree to a weaker one, such as "each gets at least half of its claim, by what was there at the beginning".

**What the resource proves about itself,** by the same way:

1. **It keeps its promise.** *If its state is sound and an operation is called as required, then the next state is sound and what is guaranteed is so.*
2. **More money never makes anybody worse off.** *If more is taken in, the state is still sound, and nobody can take out less than before.*
3. **There is a way out, and it survives the others.** *If somebody can take something out, then after any admitted program has run, and after any payment in, they still can, get no less, and get it no later than the law names.* It is given as an act that can be tried, with what it yields. Where value may fall, as in a market, the sentence says so. The way out is an operation of the resource and needs no program of anybody else.

*A way out that adds up rows* also has to be shown never to end without an answer, for instance because a sum gets too large. Adding amounts of one asset cannot, since there is never more of it than was issued. Otherwise the resource keeps a total.

**Money that arrives is not counted until it is taken in.** Anybody can pay into a resource at any time, also late, and no such payment has a place in the resource's own history ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3). So the resource's code does not see it. It sees what it has *counted*, and an act "take in 50" moves that much over, or is refused if less has arrived. It always names an amount: "take in all there is" would bring back what this avoids. Anybody may enter that act.

- *So what a step does never depends on when a payment arrives,* only on whether enough has. That holds by the way the kernel is made, and no author has to prove it. The price of a share is final as soon as the resource's own history is.
- *Without it that would be false.* 100 lie in a pot with 100 shares, and somebody joins with 100 for 100 shares. If 100 more had arrived just before, those 100 shares would take from the others. (Found and proved in the trial.)
- *Whoever joins shares in what has arrived and is not yet counted.* So a device takes in what it sees before it lets somebody join. Income that must count at once is paid by an operation of the resource, which writes, and stands in line for that.
- *A cap is possible:* what is above it is not taken in, and whoever sent it can have it back if the resource offers that.

**The base laws stay in the kernel** and rest on no proof by an author: nothing is made or lost, and nothing leaves an account without whoever holds it, or the code of the resource that holds it. They run at every step. A resource may have a check of its own run at every step too, but need not.

## 3. How a program gets in

**The build is an ordinary derivation on the log:** a pinned program over pinned inputs, which gives the same bytes on every device.

```text
source ──▶ compiler ──▶ module ─┐
laws of each resource used ─────┼──▶ checker ──▶ "this module keeps these laws"
proof ──────────────────────────┘
```

**Safety rests on the checker, not on the compiler.** The statement that is checked names the hash of the *module*. A faulty or hostile compiler then only makes something that does not pass. So the compiler may run anywhere, also on the author's own machine, and the proof may come from anybody, such as an agent.

- *In Rattle* the published theorem of the WebAssembly backend is of this kind (`module_meets_claim`). It starts from the compiler's intermediate form, so laws about the code itself speak of that form and not of the text.
- *In Rust with Lean* the proof speaks of a translation of the source. There the translator and the compiler have to be trusted, and both belong among the pinned programs. **That is a difference that counts when choosing.**

**What a resource's row holds** is two hashes:

| | |
|---|---|
| `laws` | the interface, the laws, the exact statement to be proved with a gap for the module, and the checker: its program and its limits |
| `code` | the module with the resource's own operations. It gets in by the same door |

So a resource names its checker by its laws, and another checker is a change of the laws. There is no list of approved checkers. A client can have a label for those it knows.

**Being admitted is a row that is written once,** `admitted/<hash of laws and module>`. All resources with the same laws share it. An entry that runs a program names that topic as read, which makes nobody wait, since it never changes. If it is not there, the operation refuses (`program:not_admitted`). That one look is all it costs at each step.

**Whoever submits a program never writes what it is judged by.** The statement comes from the laws, and the build itself writes the line that joins the resource's code with the submitted one. Rattle's own documents say that it does not defend against hostile source, build files or libraries. So:

- the checker is given the finished proof in the form its kernel reads, and no source text, macros, scripts or search;
- no proof with a gap, no axiom beyond those the laws name, no foreign code;
- **the law is read on its own, before anything of the submitter's is there,** so that no name or notation of theirs can change what it says;
- **whatever is taken as checked already, such as a library or an interface, is the output of a pinned derivation** and never something the submitter brings along.

**An author gets one of three answers:** it fits; it breaks this law, with an example in plain numbers; or it is *not seen*, with what is still to be shown. Only the first lets a program in. In the trial a search over 2,379 small cases found an example for both programs that were wrong.

**A law shows only what it says.** One share, somebody gives 1,000, the next one joins with 500 and gets no share by rounding. Nobody else lost anything, so every law held. So whoever puts something in names the least they want for it, and the kit asks for that.

**The aim is that the text is what runs.** The proof reaches from the module back to the compiler's intermediate form. For the last piece, from there to the text, the front end that is written in the proof language itself would have to be the definition of the language on the log. That is a large piece of work, and it gives "laws about the source code" its full meaning.

**Until then the source kept beside the module is only the author's word,** unless the build itself ran on the log (section 5), or until somebody compiles it again and gets the same module. No safety rests on that, but people and agents read the source. So a client says which of the two it is.

## 4. How others know

A small check takes less than a second. How long one of a whole program takes is not measured; it may be minutes and more than a gigabyte. Not every device can repeat that, and none in the middle of working out the ledger. **So members who can run it say so, and the entry that admits the module carries what they said.**

- Whoever wants a program admitted enters source, module and proof, and pays for the check from an allowance.
- Members who have run it sign a claim, the kind Chronolog has for every derivation. Nobody has to be drawn for it.
- **The claims of *L* + 1 enrolled members admit it.** At most *L* lie, so one of them is honest and has run it. That is the assumption the whole ledger rests on already ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)). With *L* = 10 that is 11 claims, about 36 KB, once for each program.
- The outcome follows from the entry's bytes, alike on every device. It holds for good, also when those members leave later.
- *Somebody who only copies others* is the danger here. So each first enters a hash that covers their own name and the marks of their run along the way, and shows it when enough have done so.
- **Everybody may repeat it,** and a careful person's device does so before it relies on a program. A claim that turns out false convicts whoever signed it. The program is stopped, and only the ways out stay open. What was final stays.

*A small proof of the run,* which any phone could check, is not worth it now. The Lean check of Chronolog's core takes 2.0 billion units, and by the times measured for its prover that would be one to three weeks on one computer (calculated).

## 5. Building in Chronolog's Unix

**The log has a Unix, so a build is a script that runs there,** as on any computer: a shell, files, processes that start others, `make`-like steps, and Clang. Compiling C in it is a claimed build already: the key covers the command, the image and every file it read, and two people get the same bytes (`docs/DESKTOP_APPS.md` in Chronolog OS). Checking a proof is one more command in that script. So nothing here needs a build system of its own.

**Everything runs as WebAssembly:** the checker, the compiler, the search for proofs, and what they make. What is missing for that gets built in Chronolog, for every program and not only for this (list below). The emulated Linux machine, itself WebAssembly, is there to compare with and for tools nobody has ported. No build that the ledger relies on needs it.

**Rattle's own build is made for this.** Its reference build is a Bash script in which every step is one run of the checker that prints a file for later ones: 721 runs for a ten-line program. So it falls into pieces that can be claimed one by one, run side by side and never be repeated. What stands in the way is one kind of step that takes 4.05 GB, because it loads the whole standard library each time. *Not tried in Chronolog yet, neither way.*

**What a repeatable build shows, and what it does not.** It shows that this text gave this module with these tools. That closes the gap between text and module as far as one trusts the tools. That the module keeps the laws, only the checked proof shows.

### What has to be built

| Primitive | Today | What it gives |
|---|---|---|
| **Deep recursion** | At most 1,024 nested calls, large functions counting for more. Browsers have a limit of their own, so a higher number does not help | A program's stack lies in its own memory, by a step in the build that turns deep calls into data. Then a proof may nest as deeply as memory allows, alike on every device |
| **Load once, continue many times** | Memory is kept in pages by their hash, and a resident process can be forked from a checkpoint without copying | The standard library is loaded once and kept as such a checkpoint, and each step of a build goes on from there. Rattle's largest steps take 4.05 GB because each loads all of it |
| **More memory** | At most 4 GB for a process, 64-bit memory is refused | First, load only what is used. 64-bit memory after that, once it is measured what still needs it and every browser we support has it |
| **Steps that are kept** | `cc` is a claimed build by command, image and files read. A run that reaches its limit leaves nothing behind | The same for every command. So a build goes on where it stopped, runs side by side on several devices, and repeats nothing that somebody has done |
| **Rattle's tools as commands** | The checker's two cores (1.2 and 1.3 MB) pass Chronolog's limits for engines and compiling, and still need a fixed upper limit of memory. A small finished proof took 141 MB and 40 to 70 ms (measured in the trial, outside Chronolog). For Lean a checker runs on the log already | `antt` and the compiler with its WebAssembly backend in the image, beside `cc` |
| **Admitting by claims** | A claim only spares a device the work, and lapses when its signer loses the right to decide | A rule by which *L* + 1 claims *admit*, counted at the entry's place, for good. The check runs before the entry, which brings the claims |
| **Keeping what counts** | Content nobody names may be dropped | Laws, module, source and proof are kept as long as the module is admitted |

**In this order:** deep recursion first, since without it the checker cannot be relied on. Then the checker as a command, with claims. Then loading once, which brings the compiler onto the log. Until that is done, compiling Rattle and finding proofs happen outside, which section 3 allows.

How large proofs of such programs get, and what checking them costs, is not measured.

## 6. When laws change

- **Every change waits,** tightening too. It waits at least as long as the longest way out takes, and on top of that `noticeMs`, the time in which people can be expected to look. A resource whose way out has no longest time cannot change its laws. Whoever has begun to leave leaves by the laws under which they began.
- *Where nobody else holds anything in it,* as with an offer of one's own (section 8), a change counts at once.
- **While it waits, every program that uses the resource is checked against the new laws,** without its author doing anything. There are three ways for it to pass:
  1. *One proof for all:* whoever changes the laws shows that what kept the old ones keeps the new ones. Then every program goes on.
  2. *The old interface stays,* as a thin layer over the new one, proved once. Programs go on unchanged.
  3. *A new proof for one program,* from anybody. A proof needs no trust in whoever wrote it.
- **What passes in none of these stops when the change takes effect,** and the ways out stay open. Everybody who holds something there is told while the change waits, and how many programs would stop is shown to those who decide about it. By default a change that would stop programs others use needs their holders' consent. Nobody should be put off a running system because they were not looking.
- *New code under the same laws* needs none of this. It is admitted and takes over.
- *The checker had a fault:* that is a change of the laws as well. Until it is in force, section 7 applies. The base laws hold in any case, so a faulty checker endangers what lies in resources that rely on it, and no person's account.

## 7. When a law has a hole

If every tightening waits, a hole stays open while the pot is emptied. Three means, each chosen when the resource is made and visible before the first deposit:

1. **A speed limit, with nobody in charge.** A law of the resource itself: no more than a set part leaves in a day. It is checked at every step and rests on no proof. So it bounds the loss through any other hole, also one in the way out, where stopping would not help. Its price is that leaving takes longer.
   - *It goes by a queue that nobody can jump.* Whoever leaves announces it and gets the place behind what is announced already. If the day's part went to whoever asks first, a thief could use it up each day and keep the others in. A part for each holder would not bound the whole: whoever makes shares through a hole would get a part for those too.
   - *The day's part goes by the most that was in the resource during the last ten days, rounded up* (for a tenth a day). By what is left it would shrink each day and never end. By all that was ever paid in, somebody could raise it by paying in and out. Unrounded, a small pot would never pay.
   - *So with a tenth a day everybody is through at most ten days after announcing it,* whatever others do, since nobody can announce more than is in there (20,000 random runs of 80 days with large sums going in and out: never more than ten). That is what the way out promises. It holds as long as the laws have no hole. If they have one, those who announced before the thief still get theirs. *It does not stop a thief who has money:* whoever pays in 9,000 raises the day's part to match, and can take 1,000 through the hole on the first day.
2. **Holders can stop it.** Those who together held a set part of the shares, such as a tenth, for at least a set time stop everything but the ways out, at once and for a limited time. The same shares can do that once in a period. Nobody is named. Somebody could buy a tenth to annoy others, but cannot keep anybody's money in.
3. **Somebody named can stop it,** with the same limits. Nobody, unless the resource says so.

**None of them exists for a person's account, nor for ku itself.**

## 8. Everybody brings their own logic

"I am willing to act on offers of this kind, and others may trigger it for me." **That needs nothing new: a standing offer is a resource of my own, and its code is my rule.** Call it a stall. I put into it what I am willing to give, and anybody may enter an act that uses it.

*Example:* my stall holds 100 apples. Its rule: "apples leave only if at least 2 ku for each come into my account, no more than 50 a day, until Friday. I can take everything back at any time."

**A market is a resource with laws about such programs.** It says how players may act towards each other, and each brings their own logic. Its laws might be: a rule always answers yes or no, *more money is never worse* (what I sell for 20 I also sell for 25), and *a payment for another stall changes nothing*. That a rule does not see who asks, nor other offers, needs no proof: it is not given them. Whether to give it who asks is the market's choice, since without it nobody can offer regulars less. My rule is admitted once it is proved to keep them. After that nobody has to look at it again, and the market has not seen what I want by it.

- **A trade** is one entry over the stalls of both sides and the market. It counts only if all agree. Three or more can trade in a ring the same way. What I get goes into my account as an addition, which makes nobody wait.
- **Each payment names the one stall it is for,** and counts for no other. Otherwise somebody with two stalls, each "2 for each into my account", would be paid once and give twice. **An entry uses each stall once, with the total that leaves it.** The kernel sees to that.
- *Whoever enters it pays for the work,* also if it is refused. If my rule fails or reaches its limit, that is a no, and nothing of mine changes.
- **I can lose what lies in the stall and no more,** whatever fault my rule has. If strangers could act straight on my account, they could take places in its order, and my own payments would have to wait for them. Whoever wants it all the same gives the stall a permission with a limit ([15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md) §3).
- *The price is that the money is set aside.* One stall can carry several offers over the same money.
- **Whoever enters it takes the worst for me that my rule allows.** If I take 2 and somebody else gives 3, the one between goes to whoever puts the entry together, unless the market's laws say otherwise.
- *My rule is public,* since others have to be able to run it.
- *Consent without money,* such as taking on a task or voting by a rule, is the same: the stall holds a permission to act for me in that one matter.
- *More money is never worse* is what lets two rules meet in the middle. A program that tries the seller's rule at the low price and the buyer's at the high one, and proposes the price between, is proved to find one that both accept. It knows nothing of the two rules but the market's laws. **So programs are proved against laws and not against each other.**
- *The code that finds who fits with whom* need not be trusted by anybody. The worst it can do is find nothing, or keep a difference that nobody claimed.

## 9. Allowances of machines

Computing time, memory, storage and bandwidth on others' devices are accounts like any other, with the law "never below zero". Submitted code runs only against such an account, checks of proofs too, and the free units of Spec 14 §3 are one. What a run used is counted by the program's own meter, the same on every device. What cannot be counted alike everywhere, such as time by the clock, can be no law.

## 10. What it takes the place of

The predicate that guards an object, the one asked when an object is made (`checkOnInit`), and the one that judges mints and burns of a currency (`policyPredicateRef`), all in Spec 03. *The author never chooses the laws,* as today: the kernel reads them from the resource's row as it was before the entry. What an entry adds to and does not write is never asked. Nothing runs when a window closes: "on Friday it goes to the highest bidder" is an act that anybody may enter. Between two ledgers there is no common state, so a law there can rest only on facts already proved.

## 11. Open

- **Rattle or Rust with Lean.** To be compared on the same two examples: a pot with shares, and an auction whose law is "it does not matter who made a bid", since that one speaks of two runs. The auction is proved in Rust with Lean, and written in Rattle. *Equal bids need a lot,* a number the kernel draws once all bids are in; how it is drawn is open.
- How hard such proofs are for people's agents to find. If most programs cannot be proved in reasonable time, the checked requirements of section 2 carry most of the load.
- **Who reads whose rows, and who rests on whose way out, must not form a circle.** A resource relies only on ones made before it, *also when its laws change*. Without the second half, 1,200 of 2,000 random histories ended in a circle of ways out (from the trial). For reading, one example shows the need, and it is not proved in general.
- How shares held for some time are shown by named rows alone (section 7).
