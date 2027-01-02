# 30 — Sealed Computation: secret ballots, statistics, auctions that show only the fills, offers in one step

**Status:** design. Of this spec nothing is built. Of Chronolog's side there are only the crate `rust/he`, its reference in Python and three TLA+ models (§2). What is said here of existing code was read in it on 2027-01-01, in this repository and in Chronolog, and not run. Numbers marked **[est.]** are estimates.  
**Owns:** the contracts `ballot`, `stats` and `curve_auction`; the module `he` of `crates/contract`; the bases `tally`, `cohort` and `auction::curve`; the records of §3 to §7; the tags `chronolog-ledger/{voter,voters,box,box-tag}/v1`.  
**Imports:** every byte format, hash tag and key of Chronolog's [`docs/HOMOMORPHIC.md`](../../../chronolog/docs/HOMOMORPHIC.md) ("H" here). Where the two differ, H is right.  
**Depends on:** [01](01-COMPUTATION-AND-EVIDENCE.md), [03](03-RESOURCES-AND-AUTHORITY.md), [04](04-PROGRAMS.md), [06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md), [07](07-DISPUTES.md), [17](17-LAWS.md), [26](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md), [28 §13](28-WHAT-IS-LEFT-TO-BUILD.md).

---

## 1. Can a contract be shown a result? What the code says

A contract reads a result as a row that the entry shows, as H §12.2 says. **It can't by `reads`. It can by `shown`.** This is why:

| | What the code does | So |
|---|---|---|
| `reads` of an ask | Each names `{ at, key }`, and the book looks it up at `book/state/<at>` in its own domain (`Uses::of`, `deal.rs`) | no other domain, and no topic outside the book |
| A fold of one domain | never reads another one's state (Chronolog's `CROSS_DOMAIN.md` §2) | a direct read would tie two finalities together. Not wanted |
| `shown` | An entry can show rows of a sibling domain, `of: ['self', <domain>]`. Chronolog checks the votes under that domain's root and the way to each row. The runner hands the parts to **every** program below, and the book already reads the form (`ShownFrom::SelfDomain`, `imports.rs`) | **this is the way. It is there today** |
| The domain `authority` | its entries "hold statements only" (`applyAuthorityEntry`), it holds no topics (`holdsTopics`, `domain-records.ts`), its settings are "an order and nothing else", and its state is the registers of rights | **`he` can't live there** (H §12.1) |
| `outbox`, `applyOutbox` | JavaScript reducers only. No batch program sends or takes one | not for contracts |
| The word of a sibling domain | the votes of the list `roots:<domain>`, or of `roots` where it has none, as many as that list needs (`checkRoot`) | it would be a **second trust beside `f + 1`**. §1.2 makes the two one |

### 1.1 `he` is a domain of its own

- The `he` program is bound to the topic `he`, which begins a domain, like the ledger's own. It is to be an ordinary batch program there. Nothing is changed in the authority domain or in `batch-binding.ts`.
- **Who may read it is who may read the ledger.** A result stands there in clear. So a log has one such domain for each circle of readers: `he` for what is public, and for a private ledger at `team` the domain `team/he`, which takes its readers from `team`. The program can't see who reads what. The seats do, and post no `HeSeen` and no `HeDayRoot` for a domain with other readers (H §12.1). *With one public `he`, the tally of a private ledger's ballot would be public.*
- **The roster stands in the program's config,** `HeConfig`: the epochs, and the domains that have windows. It is not in an entry. Governance sets it by a rebind, through the process that every change of a program takes. So there is no right `keyholder` that a batch program couldn't look up anyway: a fact carries its author and no rights. Every reader may write there, for `HeWant` and `HeUnseal` (§6). All else counts only from the seat that it names.

### 1.2 One trust: `f + 1` keyholders, in both directions

**From `he` to the ledger.** The log gets a list `roots:he`: the seats of the epoch in force, a weight of 1 each, `quorum: f + 1`, `liars: f`. An honest seat signs a root only once it has folded the domain itself. So a root with `f + 1` votes has an honest one among them, and is what the program gives. Whoever could forge a root could have posted the false result as well. Nobody is trusted beyond that, and the word takes `f + 1` votes, some 11 KB for `n = 7` **[est.]**, where a list of 100 voters would take 51 of them and go past half of what an entry may show (384 KiB).

- The list and the roster change in one act: the rebind of §1.1, and the step that names the new list. *If Chronolog can't carry both out together, the list goes first and the epoch begins after it.* `HeDomain.health()` in the kit says so where the two differ.
- A vote counts only under the log's last step. After any step the seats sign the root they have once more. So old results stay showable, by the word of the seats in force, until the program drops the rows: that is when the tail of their epoch has ended (H §12.3).

**From the ledger to `he`.** A contract writes a request or a job as a row of its own state (§3.2). It sends nothing. Each keyholder is a member who folds the ledger. Once the row is **final**, it posts `HeSeen { v, seat, kind, domain, topic, path, row }` with the row's bytes, if the program at that topic is the one that the scope names. The `he` program takes the row in when **`f + 1` seats of its epoch posted the same**. That needs no signed root of the ledger, which a ledger of members may not have, and is the rule that everything else of H goes by.

**What was weighed and left out**

| | Why not |
|---|---|
| `f + 1` signed `HeResult`s as statements in the deal | every contract would keep a roster and hear 3.3 KB of signature for each seat, and the budget of a key would be checked nowhere |
| The `he` topic inside the ledger's domain | a ceremony for each ledger, and the book would have to let another program stand beside it |
| A new word by which a program reads another domain | two finalities in one fold, and no evidence for a judge |
| `HeSeen` with a shown row of the ledger | makes the ledger's root signers a third party to trust |

### 1.3 What [01](01-COMPUTATION-AND-EVIDENCE.md) has to say about it

A result is **somebody's word**. No replica came to it, and no replica can: whether a share is right only those with the seeds know. What anybody with the content can check is that the evaluated ciphertexts are the right ones (`he-eval`), and that the posted shares add up to the values. H §2.2 says the same. A seat that posted another share leaves a signed contradiction, which the program keeps (`dissent`, under `jobRef` and the seat).

Three rules follow, and every contract here keeps them:

1. **The reader brings the pins.** The contract's own state names the `he` domain, and at the opening of each poll, period or round the epoch (`eid`) too. `eid` has the log, the `he` domain and the roster in it. `kid = H("kid", bytes(KeyRequest))` has all that the key was asked for with: `eid`, set, scope, nonce, `dmax`, `jobs`, `life` and `minContributions`. So whoever is appointed later can't be passed off as those to whom people sealed something. They can still sign a false root of `he` while they hold `roots:he`; so a contract trusts `f + 1` of the seats at the opening **and** `f + 1` of those at the showing.
2. **A result that isn't there is no verdict.** A missing row, one shown to be absent, or an old state gives `no:NOT_YET`. It is never 0, never "refused", never a bid that didn't open. What ends the waiting is a time in the contract, and then everybody is where they were before.
3. **Money doesn't rest on it.** Whatever numbers come, the base hands out no more than lies there and takes from nobody more than they put in (§8). What false numbers can do is name the wrong winner.

Text for the same commit as the code:

- `AGENTS.md`, principle 2, at the end: *"A number that keyholders decrypted is the word of `f + 1` of them, and nobody can run it again. A contract that goes by one names them beforehand, waits where it is missing, and keeps its money laws whatever the number is (Spec 30 §1.3)."*
- `AGENTS.md`, principle 3: *"It uses `@chronolog/he` from the npm release and copies none of it. Contracts never hold a ciphertext of a computation."*
- Spec 01 §2, a row: **Take the keyholders' word** · a row of the log's `he` domain with the way to it · `f + 1` of the seats that the contract named · Spec 30.

### 1.4 A ledger that others check

A watch at home can look up rows of home's contracts and nothing else. So on a ledger with `home` set the rules refuse every other part, `SelfDomain` among them, whatever that domain is called (`import:not_checkable`). The watch checks the same by itself, and no step holds that was shown one ([07 §7](07-DISPUTES.md)). *Built.* So none of this spec's contracts runs there. It would take the votes under `roots:he` in the evidence of a step, as [07 §7.3](07-DISPUTES.md) designs it for a third ledger. That isn't built either.

---

## 2. What this spec needs of Chronolog

H has all of it in its text now. **Built is only what the crate `rust/he` has,** with its reference in Python (`rust/he/ref`) and the models `specs/tla/Keyholder*`. No log runs any of it.

| Needed | H | There today |
|---|---|---|
| The `he` domain and its program, one for each circle of readers, the roster in its config, the list `roots:<he domain>` | §5, §12 | the ceremony's functions in the crate, and the models. No program, no preset |
| Names: `domainId`, `eid`, `kid`, `lid`, `jobRef`, `boxId` | §4.2, §5, §10.1, §11.2 | the crate |
| The predicate's bytes in the contribution, and the kinds `range`, `choose`, `monotone`, `square` | §9.3, §11.1 | the crate |
| `he-seal` and its proofs | §9 | the crate's function that it is to run. No module, no proof, no measurement |
| Jobs: `sum`, outputs with `each`, inputs that are left out, a bit for each | §10 | the crate's `eval`. No derivation `he-eval` |
| Inputs by the beginning of a key: `begins` in `Job.inputs` | §10.1 | no, the crate has `prefix` and `list` alone |
| `declared(hash) → 0 \| 1` for contracts, `tx.declared(hash)` for reducers | §10.1, §14.1 | no |
| Windows that are wanted (`HeWant`), and boxes that the program opens (`HeUnseal`) | §6, §7.5 | the cryptography in the crate. No program |
| Rows for results, refusals and opened boxes | §12.3 | no |
| `@chronolog/he`, `he-keyholder` | §14.1 | no |

**Why `declared`.** A log orders an entry only once the content it declares is there. Without that word one voter who withholds their ciphertext would stop the whole ballot: no keyholder could say that it is invalid, only that they lack it.

**A number to face.** A vote has a ciphertext of 104 KiB and a proof of up to 2 MiB. So a ballot of 1,000 votes is 0.1 GB of ciphertext and **up to 2 GB of proofs**, which whoever orders the votes has to hold, and which every keyholder checks. The kit allows 1,000 voters (`BALLOT_MAX_VOTERS`) until it was measured. What would help: proofs folded in groups before the close, or a smaller proof (H §9.4).

---

## 3. What all contracts here share: `crates/contract/src/he.rs`

### 3.1 Functions

BLAKE3 comes from the crate that the workspace has (`=1.8.9`). The tags are H's.

```rust
pub fn h(tag: &str, x: &[u8]) -> Id;                                     // H §4.2
pub fn domain_id(log: &Id, name: &str) -> Id;                            // H §4.2
/// `<domain>/book/state/<hex of me>`: the whole name of this contract's topic.
pub fn my_topic(q: &Question, mine: &Mine) -> String;
pub fn scope(q: &Question, mine: &Mine, program: Id) -> Scope;
pub fn kid(request: &KeyRequest) -> Id;                                  // H("kid", its bytes), H §5.6
/// The label of the window that ends at `end_ms` (H §5.6). `domain` is this ledger's `domain_id`.
pub fn window_lid(eid: &Id, domain: &Id, window_ms: u32, end_ms: u64) -> Id;
pub fn job_ref(q: &Question, mine: &Mine, key: &[u8], row: &[u8]) -> Id; // H §10.1, over the row's very bytes
/// The rows that the entry shows of the domain `he`, and of no other word.
pub struct He<'a> { /* parts with of == SelfDomain { he } and through_ms present */ }
impl<'a> He<'a> {
    pub fn of(q: &'a Question, he: &DomainId) -> Self;
    /// NOT_YET where the row isn't among those shown, or is shown to be absent.
    pub fn row<T: Cbor>(&self, table: &str, key: &[u8]) -> Result<T, No>;
    pub fn result(&self, kid: &Id, job: &Id, want: usize) -> Result<Values, No>;
}
```

`of` takes only `ShownFrom::SelfDomain`. A row of `Source`, `Log` or `None` counts for nothing, whatever its path. `program` of a scope is the contract's own hash, from `ShownAsk.program` of its own ask.

`No` codes of this module: `NOT_YET = 50`, `NOT_DECLARED = 51`, `OTHER_KEY = 52`, `INCONSISTENT = 53`, `NO_EPOCH = 54`.

### 3.2 What a contract writes for keyholders

```rust
record! { Contribution {                       // one row of an input. Under 400 bytes
    v: u64 = "v", ctx: Id = "ctx", ctid: Id = "ctid",
    pred: Rc<[u8]> = "pred",                               // the canonical bytes of the Predicate, some 110 at most
    cas: Rc<str> = "cas", proof: Rc<str> = "proof",        // "cas:sha256-<hex>", so the runner links them
} }
```

`KeyRequest`, `Job`, `Predicate` and `Contribution` are H's records (§11.1). The first two are each the whole value of a row under `ask/…` and `job/…`. A `KeyRequest` names the epoch by its `eid`. The contributor is not in the contribution but in its key.

- **The predicate stands there whole and not as a hash.** The seats reckon the message bounds from it (H §8.4), and a hash doesn't give them. The contract works it out itself and writes the bytes, and takes none from whoever contributes.

- `ctx = H("ctx", me ‖ round[32] ‖ contributor)`. The contract works it out itself and writes it. So a copied ciphertext has another `ctx` than its proof, and is left out.
- `nonce = SHA-256` with the prefix `chronolog-ledger/he-nonce/v1` of `me ‖ round`. So nobody chooses it, and each round has one key.
- **Each contribution has to be declared:** `state.declared(cas) && state.declared(proof)`, else `NOT_DECLARED`.
- **A bad input is left out, and the job goes on** (H §10.2): a proof that fails, a listed path without a row, a row that is no `Contribution`. It counts as the ciphertext of zero, keeps its index, and its bit is 0.
- **The rows that a job names stay as they are until its result or its refusal is there,** and nobody adds one that it would take (H §10.1).
- **A job takes its inputs by the beginning of their keys** (H §10.1). A contract's row has just one step below its topic, its key (Spec 05). So `inputs` is `{ prefix, begins }`: `prefix` the empty list, `begins` the first bytes of the key, such as `cast/<p>/`. What stands before the last separator is of fixed length and no contributor chooses it, so nobody gets a row into another job. All keys that one job takes are of one length here, so their order is that of their bytes.
- A contract never lists its contributions. It counts them as they come.

### 3.3 Rows of `he` that contracts read

| Table, key | Value | When |
|---|---|---|
| `epoch`, `u64be number` | `{ eid, f, n, startDay, days, tailDays }` | ready (H §5.4) |
| `key`, `kid` | `{ pkid, cas, endsMs }` (and `rlk` for B13, which nothing here uses) | the public key counts |
| `result`, `jobRef` | `{ kid, header, inputs: uint, included: uint, bits: bstr, count: uint }`. `bits`: bit `i mod 8` of byte `⌊i/8⌋` says that input `i` counted. At most 16,384 inputs | `f + 1` the same `HeResult` |
| `values`, `jobRef ‖ u16be c` | `[int]`, values `1024·c …`, all outputs one after the other | with it |
| `refused`, `kid` or `jobRef` | `{ why }`: `scope`, `ended`, `bound`, `job`, `few` or `budget` | H §10.3. Seats post `HeRefuse` without a reason, and the row then says `job` |
| `open`, `boxId` | `{ lid, key: bstr32 \| null }`. `null`: it opens to nothing, for everybody alike | `HeUnseal` (H §7.5) |

In a path: `['tree', …segments of the domain, '', <table>, <key bytes>]`. The program never changes a row of these once it is written. **It drops them when the tail of their epoch has ended.**

### 3.4 The steps of a job

```text
contract writes ask/  → final → HeSeen ×(f+1) → key parts ×(f+1) → HeConfirm ×(f+1) → key/<kid>                people contribute
contract writes job/  → final → HeSeen ×(f+1) → he-eval, HeHeader ×(f+1): the job is taken, and its budget
                      → HeShare ×(f+1) → HeResult ×(f+1) → result/, values/ → root signed → shown to the contract
```

One job waits for the ledger's finality, then for four exchanges among the seats, each closed in `he` before the next, and then for the root. That is why §5.3 asks for several points at once.

---

## 4. `ballot`: a vote of which only the sum comes out

### 4.1 What it is

**An account whose word is a vote.** It holds no money. Because a member, a helper or a holder of a right in an `account` can be any account ([28 §13.7](28-WHAT-IS-LEFT-TO-BUILD.md)), a board that decides in secret is an `account` whose one member is a ballot, and **neither `account` nor the book changes.** One ballot account serves for as many polls as people like.

How it is decided today, and what changes:

| | Today | With a ballot |
|---|---|---|
| An `account` decides | each member's id stands in `word/<id>`, for everybody to read, or they sign the deal | who took part is seen, how they voted isn't |
| The log's rules, by voices | `voice` in the authority, or `chronolog/votes` at `<votes>/<vote>`: name by name. The names are hashes, and every voice can be read | §4.6 |
| The signers' steps | signatures | stay as they are. Who signs for a log has to be known |

### 4.2 Records

```rust
record! { Rules {                             // its first words, and so in its id
    he: DomainId = "he",
    epoch_days_left: u32 = "epochDaysLeft",  // the epoch's days have to last this much longer than the poll's close. At least 1
    openers: Group = "openers",               // who may open a poll. Group is `contract::account`'s
    electorate: Electorate = "electorate",
    need: Part = "need", of: Of = "of",       // "all" | "voices", as in Chronolog's deciding.ts
    least: Part = "least",                    // this part has to take part. [0, 1]: none has to
    vote_ms: u64 = "voteMs",                  // 1 h to 21 days
    hold_ms: u64 = "holdMs",                  // for so long a poll that passed can be carried out
    give_up_ms: u64 = "giveUpMs",             // after the close without a result. At least 1 day
    fewest: u32 = "fewest",                   // minContributions. At least 3
    speaks_for: Vec<Id> = "speaksFor",        // whose deals it agrees to. At most 16, sorted
} }
choice! { Electorate {
    Account = "account" { at: Id = "at" },        // the members of that `account`, read from its row `rules` by `reads`
    Opener = "opener" {},                         // each poll brings a root, and the openers answer for it
} }
record! { Part { num: u64 = "num", den: u64 = "den", } }       // more than num/den
record! { Poll {
    eid: Id = "eid", kid: Id = "kid", body: Rc<[u8]> = "body", // OpenBody, at most 1,536 bytes; empty: a question without a deal
    options: u32 = "options",                                  // 2 to 256. With a body just 2: 0 is yes, 1 is no
    picks: u32 = "picks",                                      // how many one may choose. 1 with a body
    text: Id = "text",                                         // SHA-256 of what was asked, which the app shows
    total: u64 = "total", voters: Voters = "voters",
    close_ms: u64 = "closeMs", cast: u32 = "cast", stage: Stage = "stage",
} }
choice! { Stage {
    Open = "open" {}, Closed = "closed" { job: Id = "job" },
    Counted = "counted" { tally: Vec<u32> = "tally", taken: u32 = "taken", passed: bool = "passed" },
    Lapsed = "lapsed" { why: u64 = "why" },       // 0: nobody answered in time; else the number of §3.3's word, `scope` being 1
} }
```

`Voters` is `{ root, count, total }`. The electorate of an `Opener` is a **tree of sums**: leaf `(SHA-256("…/voter/v1" ‖ who ‖ u64be w), w)`, node `(SHA-256("…/voters/v1" ‖ hl ‖ u64be wl ‖ hr ‖ u64be wr), wl + wr)`, leaves ascending by `who`, padded with zeros to a power of two. So the total is in the root, and nobody can name a smaller one to pass a vote with. Of an `Account` the contract builds the same tree from the members it reads when the poll opens. So later changes of the members don't touch a poll that runs.

`total` is at most 65,535 (H §8.4), and every weight from 1 to 32,767, the largest coefficient of a plaintext (H §9.3).

State: `rules`; `poll/<p>` with `p` of 16 bytes, chosen by whoever opens it; `ask/<p>`; `cast/<p>/<who>` (54 bytes, within the 64 of a key); `job/<p>`. `round = p ‖ 0^16`.

### 4.3 Wishes

| Wish | By | Does |
|---|---|---|
| `open { poll, body, options, picks, text, voters? }` | the openers, a group by weight and threshold | shows `epoch/<n>`. Checks that the epoch lasts and that its tail covers the key's life, else H refuses the key (`ended`), and that `p` is new. Writes `poll/` and the `KeyRequest`: `eid, B12, dmax = options, jobs = 1, life = voteMs + giveUpMs` (at most 30 days), `minContributions = fewest` |
| `vote { poll, who, weight, way?, c: { ctid, cas, proof } }` | `who` speaks | open, `atMs < closeMs`, `who` in the tree with that weight. `pred` is the bytes of `choose { k: options, w: weight, least: 0, most: picks }`, worked out here. Writes the contribution over an earlier one of theirs. `cast` counts people, not votes |
| `close { poll }` | anybody, `atMs ≥ closeMs` | writes the `Job`: `inputs` that begin with `cast/<p>/`, circuit `[["sum", 0]]`, outputs `[[0, [0 … options−1]]]`, and its `jobRef` into the stage. With fewer than `fewest` who cast: `Lapsed` at once |
| `count { poll }` | anybody | shows `result/` and `values/`, or `refused/`. The base decides (§4.4) |
| `lapse { poll }` | anybody, `atMs ≥ closeMs + giveUpMs`, not counted | `Lapsed`. The same question can be put again |
| `carry { poll }` | anybody | `Counted { passed }`, `q.plan == body.id()`, no later than `closeMs + giveUpMs + holdMs`: **`agrees: to speaksFor`**. Writes nothing. That it happens once is for the deal's own `once` to see to |
| `clear { poll }` | anybody, once counted or refused, or lapsed without a job | drops the rows of `cast/`, 32 at a time. The tally stays. After a lapse with a job that nobody answered the rows stay (§3.2) |

*An empty ballot is an abstention:* it counts for `least` only if it came in, which `included` says.

`body` stands in the poll whole, so everybody sees what they vote on. It names the ask `carry { poll }` itself, which works since `p` is chosen beforehand.

### 4.4 The base `crates/contracts/tally`

```rust
pub struct Rule { pub need: (u64, u64), pub of_all: bool, pub least: (u64, u64) }
/// None: these numbers can't be a tally of this electorate.
pub fn decide(r: &Rule, total: u64, picks: u64, tally: &[u64], cast: u64, included: u64) -> Option<bool>;
/// Whether a vote may come in, and whether a poll may go on to a stage.
pub fn may_cast(now: u64, close: u64, open: bool) -> bool;
pub fn next(stage: u8, event: u8, now: u64, close: u64, give_up: u64) -> Option<u8>;
pub fn carries(stage: u8, passed: bool, same_plan: bool, now: u64, until: u64) -> bool;
```

`decide` is `None` if `included > cast`, if any option has more than `total`, or if they all together have more than `total · picks`. Products are in `u128`, compared and never divided. Taking part is measured in people (`included` of the electorate's `count`), the decision in weight.

**Laws, proved in Lean over the Rust** (`crates/contracts/tally/proof/TallyProof.lean`):

| Theorem | Says |
|---|---|
| `passes_iff` | it passes just when more than `need` of the weight said yes and more than `least` of the people took part |
| `both_never` | with `need ≥ 1/2` and one pick, yes and no never both pass |
| `impossible_is_none` | numbers that no electorate of that total could give decide nothing |
| `waiting_is_no_verdict` | no stage but `Counted` carries anything: not closed, not lapsed, not refused |
| `once_counted` | from `Counted` and `Lapsed` nothing leads on, whatever is shown later |
| `nothing_before_close` | there is no job before the close, and no vote after it |
| `carries_its_own` | it agrees to the one plan that was asked about, and only within its time |
| `one_job` | over any sequence of events there is at most one job |

*Tested and not proved:* that the shell keeps one row for each person. That it is the last one follows from the key.

### 4.5 What it doesn't give

- No proof against buying votes: a voter can show their seed (H §2.2).
- Who took part, and their weight, is public. A weight that nobody else has makes nobody's vote readable by itself, since only sums come out.
- **Where all vote the same, the tally says how each voted,** and everybody but one together know the last one's vote. `fewest` is at least 3, the kit warns below 10.
- `f + 1` seats together can read every vote. So the app names them beside the ballot (§7).

### 4.6 Votes on the log's own rules

The place is there: a rule's `votes`, the topic below which the voices stand, where the program at `<votes>/<vote>` counts and the authority is **shown its outcome** under that domain's final root (Chronolog's `AUTHORITY_MODEL.md`, "How a proposal is decided"). So nothing of the authority changes. **`chronolog/votes` gets a setting `secret: { he, seats }`**, in Chronolog:

- It is a reducer in JavaScript, and it has to be: only the host's `tx.ballot` says who has a voice, and batch programs aren't told. It takes the steps of §4.3, with `decision/<vote>` as its scope's topic. Contributions of a secret vote stand in that one topic and not in `decision/<vote>/<part>`, since a job takes one topic's rows.
- It needs the kernel's words `tx.declared(hash)` (H §14.1) and `shownRow` for `['self', he]`, of which the second is there.
- `voteMs` is required, and nothing passes early. `{ for: voter }` is refused there: somebody who votes for others would show by their weight who trusts them. Without `secret` all stays as it is.
- It writes `outcome` only from a result. **Lapsed is neither `passed` nor `refused`:** the proposal stands until its own time is over, and can be put again openly.
- *Who counts must not decide alone on who counts.* A change of the `he` roster, or of `roots:he`, is decided by **open** voices (`kinds: { … }`). Else keyholders could count themselves into office. The same goes for whoever replaces keyholders that stay away: an open vote never waits for them.
- `tally::decide` and the rule in `deciding.ts` are two texts of one rule. A suite puts the same cases to both (§9).

---

## 5. `curve_auction`: one price, and only the fills come out

### 5.1 Which program

H §13.4 says what it asks of the scheme and leaves the contract to the ledger. In the code `auction` is the proved base, and `solver_auction` the contract with rounds of 6 bids in one row. This one has up to 256 bids, several jobs, and pays when asked. So it is **a program of its own over the same base**, and the mode is the kit's: `openAuction({ mode: 'sealed_fills' })` begins this one, `mode: 'sealed_bids'` opens a round of `solver_auction` (§6). Each auction is an account of its own, as a job of `solvers` is.

### 5.2 Records

First words: `{ he, seller, sell, pay, lot: u64, first: u64, step: u64, levels: u32, limbs: u32, bits: u32, places: u32, leastDeposit: u128, probes: u32, closeMs, giveUpMs }`.

- Price of level `p`: `first + p·step`, over `PRICE_SCALE`. `first` is the least price the seller takes. `levels` up to 1,024 and `limbs · levels ≤ 4,096`.
- `places` is a power of two up to 256, `bits = min(15, 16 − log2 places)` (H §13.4), and `limbs·bits ≤ 32`. The lot is below `2^(limbs·bits)`, and so below `2^32`, as `most` has to be.
- `probes ∈ {1, 3, 15}`, the kit's default 15.
- `rounds = ⌈log_{probes+1}(levels + 1)⌉`.
- **`dmax = limbs · (probes · rounds + 2 · places)`, `jobs = rounds + 1`.**

With `levels = 255`, `limbs = 3`, `bits = 8`, `places = 256`, `probes = 15`: 2 rounds, `dmax = 3 · (30 + 512) = 1,626`, `κ = 51`. With `n = 7` the key has room for 1,382 sums. **With `n = 10` it has room for 30** (H §13.4), so an auction of 256 needs a roster of 4 or 7.

State: `auction` (the above, `stage`, `count`, `low`, `high`, `job`); `ask`; `bid/<u16be slot>` (a `Contribution`, which no claim touches); `who/<u16be slot>` `{ who, deposit, budget, done }`; `slot/<who>`; `job/<u8 n>`; once settled `fills`, the fill of every slot in order: 256 numbers below `2^32`, at most 1.3 KB.

### 5.3 The way it goes

1. **Begin.** The seller pays the lot in. The entry shows the epoch, and the contract writes the `KeyRequest`, with a `life` that reaches to `closeMs + giveUpMs`. The epoch's tail has to cover it, so the rows of a result last as long as anybody can settle by them.
2. **Bid**, before `closeMs`: `{ who, deposit, budget, c }`. `deposit ≥ budget` and `≥ leastDeposit`, all of it paid in. `pred` is the bytes of `monotone { levels, limbs, bits, most: lot, first, step, scale: PRICE_SCALE, budget }`, with `PRICE_SCALE` = 10^6. So `d_p · (first + p·step) ≤ budget · 10^6` for each `p`. A second bid of the same person takes the place of the first, and the deposit is made up or given back. In a full auction a larger deposit takes the place of the smallest, as in Spec 26 §3.2.
3. **Close.** The inputs of every job are the rows that begin with `bid/`, in the order of the slots. Slots are given out one after the other and none becomes empty. The first job: `sum`, and its coefficients for the limbs of `probes` levels, evenly spread.
4. **Look** `{}`, by anybody, shows a result. `D(p) = Σ_r value_r · 2^(bits·r)`. Kept is `low`, the highest level known to have `D ≥ lot` (−1: none yet), and `high`, the lowest known to have less (`levels`: none yet). The next job asks between them. At `high = low + 1` it is found: `p* = low`.
   - `low = −1`: the lot isn't sold out even at the least price. Then `p* = 0`, everybody gets `d_i(0)`, and the seller gets the rest back.
5. **Fills**: one job, `["each", J]` with the limbs of `p*` and of `p* + 1`, if there is such a level. Input `i` is slot `i`, also where another one was left out.
6. **Settle** `{}`, by anybody, shows the fills' result. The base looks at all of it (§5.4). **The contract writes down all it needs of it, once:** the totals, and every slot's fill in `fills`. From then on nothing rests on the rows of `he`, which go when the epoch's tail ends. It can be done until the auction is given up, and not after.
7. **Claim** `{ slots }`, by anybody, up to 8 at a time: an answer pays at most 16. It shows nothing of `he`: the contract goes by its own `fills` and the price, however late somebody comes. Each slot gets its fill and what is left of its deposit. `claimSeller` gives the proceeds and what wasn't sold. All of it is `owed` ([04 §4](04-PROGRAMS.md)).
8. **Give up**, by anybody, from `closeMs + giveUpMs` on where it isn't settled, or at once where the key or a job was refused: everybody can claim their whole deposit, the seller the lot. So it ends where nobody showed a result in time. An auction is settled or given up, and never both.

*What comes out:* `D` at `probes · rounds` levels at the most, and each bidder's demand at two levels. Their deposit and budget are public from the start, so whoever wants to hide how much they can spend puts in more. `probes = 1` shows the fewest points and takes 8 jobs for 255 levels instead of 2.

### 5.4 The base: `auction::curve`

For `i` by slot, `hi_i = d_i(p*)`, `lo_i = d_i(p*+1)` (0 where there is no such level), `L = Σ lo`, `H = Σ hi`, `M = H − L`, `R = lot − L`, `C_i = Σ_{j ≤ i} (hi_j − lo_j)`:

```text
fill_i = lo_i + ⌊R·C_i / M⌋ − ⌊R·C_{i−1} / M⌋           sold out
fill_i = hi_i                                            not sold out
cost_i = ceil_cost(fill_i, price(p*))
```

By adding up to `i` the parts come to the lot without a rest. Who has which slot is worth one unit at the most.

```rust
pub struct Found { pub lot: u64, pub price: u64, pub d_hi: u64, pub d_lo: u64, pub sold_out: bool }
/// None: these numbers aren't those of a clearing.
pub fn settle(f: &Found, hi: &[u64], lo: &[u64], deposits: &[u128]) -> Option<Totals>;
pub fn fill(f: &Found, hi: &[u64], lo: &[u64], i: usize) -> u64;
pub fn probe(low: i64, high: i64, probes: u32) -> Vec<u32>;
pub fn narrow(low: i64, high: i64, at: &[u32], demand: &[u64], lot: u64) -> Option<(i64, i64)>;
```

`settle` is `None` unless `lo_i ≤ hi_i` for all, `H = d_hi` and `L = d_lo` as the search had them, `L < lot ≤ H` (or `H < lot` and not sold out), and `ceil_cost(hi_i, price) ≤ deposit_i`. `narrow` is `None` where demand rises with the price. **Then the contract takes nothing in:** the auction waits for its time and everybody has their money back. One wrong number is enough for that, and with honest keyholders there is none, since each bid came with its proof.

**Laws** (`crates/contracts/auction/proof/CurveProof.lean`), for any numbers whatever:

| Theorem | Says |
|---|---|
| `fills_are_the_lot` | sold out: the fills come to the lot, exactly |
| `within_their_curve` | `lo_i ≤ fill_i ≤ hi_i`: nobody gets more than they asked for at that price, nor less than at the next |
| `never_above_deposit` | `cost_i ≤ deposit_i` |
| `nothing_lost_curve` | costs and what goes back are the deposits; fills and what goes back are the lot |
| `price_is_highest` | with demand that falls, `p*` is the highest level at which the lot is sold out |
| `search_ends` | after `rounds` answers that `narrow` takes, `high = low + 1` |
| `order_of_claims` | what one gets doesn't depend on who claimed before |
| `given_up_gives_all` | after giving up, everybody's claim is their deposit, and the seller's the lot |

---

## 6. Offers in one step

### 6.1 Not as sealed entries

H §7.1 can seal whole entries of a domain that is `sealable`. **The ledger isn't,** and H says so too (§7.1, §14.2): the binding of a batch program and `sealable` refuse each other. It has windows, which are apart from that. Four reasons:

1. **What an entry touches and costs follows from its bytes before it runs:** topics, fuel, signers and content from `bound` ([04 §2](04-PROGRAMS.md), [14](14-TOPICS.md)). Of a sealed one nobody can say any of that. Members who agree topic by topic couldn't give it a place, and nobody could hold it to a limit.
2. **All money would wait for the keyholders.** In a sealable domain state is final only once every window with sealed entries is open or void (H §7.3). One sealed offer, from anybody, and more than `f` seats away: then no payment in the ledger becomes final.
3. A void entry pays in no deposit, so nothing holds off whoever sends thousands.
4. What has to be hidden is the price, and not that somebody takes part in a round. The deposit shows that anyway.

*What sealed entries would still be for:* domains in which that somebody writes is no news and nobody's money waits. To be used for more, the header would have to say topics, fuel and signers in clear.

**So the wish is sealed, and the entry isn't.** The entry is an ordinary one, pays the deposit in, and carries a *box* to the window that ends with the round.

### 6.2 The box

```text
lid      = H("lid-win", eid ‖ domainId(ledger) ‖ u32le(windowMs) ‖ u64le(day) ‖ u32le(window))     of the window that ends at endMs, H §5.6
kem, K   = Encaps to lid's key                                                H §6.4
ctx      = me ‖ round[32] ‖ who
body     = pt ⊕ SHA-256("chronolog-ledger/box/v1" ‖ K ‖ ctx ‖ u32be 0) ‖ …1 ‖ …          at most 128 bytes
mac      = SHA-256("chronolog-ledger/box-tag/v1" ‖ K ‖ ctx ‖ body)
Box      = { kem: bstr (LkemCt), body: bstr, mac: bstr32 }
boxId    = H("lk-ct", kem)
```

**A window is a label like any other,** with seeds of its own: to open one opens no other. Its key is the sum of parts that the seats' day roots vouch for (H §6.3).

**The contract looks at `kem` before it takes a box in:** it has to be a canonical `LkemCt` with the round's own `lid`, and every packed value below `q`. That takes whole numbers alone. Else the entry is refused. It has to be so, since `HeUnseal` is refused as a whole where one `kem` is malformed or its label isn't open. Such a box would never get a row, and one stranger could hold up the round.

`ctx` binds it to the bidder: who copies somebody's box into a bid of their own has one that doesn't open. To open one, contracts need only hashes (`contract::he::unbox(key, ctx, body, mac)`).

`pt` is canonical CBOR: `{ quantity: u64, maxPriceNum: u64 }` for `solver_auction`, `{ amount: u128 }` for `solvers`. The salt goes, since `K` is fresh.

`kem` has some 4,200 bytes and a row 4,096. So the contract keeps it in two rows, `box/<round>/<slot>/0` and `/1`, until the round is over: then whoever unseals it finds it in the state, also a member that began from a checkpoint. With the body the ask stays far below its 16 KiB.

### 6.3 What becomes of the two contracts

| | `solver_auction` | `solvers` |
|---|---|---|
| Time | `endMs` in place of `commitEndMs` and `revealEndMs`; a multiple of `windowMs`, which the round names as the config of `he` has it. With another one nobody finds a key to seal to | the same for `offersEndMs`, `openEndMs` |
| At the opening | shows `epoch/<n>` of the day that `endMs − 1` falls on, and keeps `eid` and `lid`. Without one `NO_EPOCH` | the same |
| One enters | `bid { bidder, deposit, round, box }`. A new one before the end takes the place of the old one | `offer { solver, bond, box }` |
| `RevealBid`, `Open` | **gone** | **gone** |
| Afterwards | `clearRound`, from `endMs` on, shows `open/<boxId>` for every box, each with the round's `lid`. One that is missing: `NOT_YET`, and never "didn't open" | `settle` begins when `unbox` was called, once, with all rows |
| A box for another window or epoch, or a malformed one | refused when it comes (§6.2) | the same |
| A box that opens to nothing, or isn't an offer that the contract takes | loses the `forfeit`, as who never opened did (`quantity = 0` in the base). No honest device makes one. Without it a stranger could fill a round with empty boxes and large deposits | loses the bond |
| No result by `endMs + giveUpMs` | `voidRound`, by anybody: all deposits and the lot go back | `voidJob`, the same |
| `bid-commit/v1`, `offer/v1` | gone | gone |

**The bases and their proofs stay as they are:** `clear_uniform_batch`, `forfeited`, `offers`. Only `offers`' turns still cost a bond for who doesn't pay.

*What gets better:* nobody has to come back, and nobody can look at the others' offers and then keep their own shut, which today costs the forfeit and is then allowed (Spec 26 §3.2). *What gets worse:* `f + 1` seats together can read offers early, which nobody can today; and with more than `f` away the round ends with everybody's money back.

**The way it goes.** The first bidder's device posts `HeWant` for the window. The seats reveal it once the ledger is closed through its end, so nobody can date an offer back to before it. Any device, the seller's as a rule, posts `HeUnseal { v, kems }` with up to 8 `kem`s from the state, and then `clearRound`. `windowMs` is 60,000 for a ledger: a seat then has 1,440 · 15 = 21,600 leaves a day for its `HeDayRoot` (`n = 7`).

---

## 7. `stats`: sums of what nobody shows

**First words:** `{ he, owner, people: Electorate, asks: [Ask], periodMs, fewest, giveUpMs }`, `fewest ≥ 5`.

```text
Ask = { kind: "sum",     bits }          a number below 2^bits, bits ≤ 32      predicate monotone { levels: 1, limbs, bits: 8 or less, most, first: 0, step: 0, scale: 1, budget: 0 }
    | { kind: "buckets", k, w: 1 }        which of k it is                     predicate choose { k, w: 1, least: 1, most: 1 }
    | { kind: "spread",  bits }           sum and sum of squares, bits ≤ 16     predicate square { bits, limbs }
```

*Not `range` for a sum:* a coefficient's sum has to stay below 65,536 (H §8.4), so a number of any size comes in limbs of `16 − ⌈log2 people⌉` bits, as a bid does. The same bound holds for the limbs of `square`, which have `⌈bits/limbs⌉` bits. `range` is for numbers that are small by themselves.

One contribution a person, an ask and a period. `period p` is `⌊atMs / periodMs⌋`, and a period is closed in the next one. State: `rules`, `period/<u32be p>` `{ eid, kid, cast, same, stage }`, `ask/<p>`, `in/<u32be p>/<u8 ask>/<who>`, `job/<p>/<ask>`, `out/<p>`. A job's inputs begin with `in/<p>/<ask>/`. The wishes are `give`, `close`, `count`, `lapse`, `clear`, by the rules of §4.3. One key a period, `jobs` = the number of asks, `dmax` = their coefficients. Other contracts read `out/<p>` by `reads`, such as a joint limit.

**Differences.** Two periods whose people differ by one say what that one gave, if the others gave the same. So the contract counts in `same` who of the last released period gives again, and by `|A △ B| = a + b − 2·same` lets a period close only if that is 0 or at least `fewest`. Else it goes into the next one (`TOO_CLOSE`). That costs no look at any list.

**Base `crates/contracts/cohort`, laws:** `one_a_period` (two jobs of an ask never take the same period), `fewest_or_nothing`, `apart_or_same` (released periods, one after the other, differ in nobody or in at least `fewest`), `sum_says` (the limbs put together are the sum, if every limb's sum stayed below `2^16`), `mean_says`.

**What it doesn't promise:** the third rule looks at neighbours alone. Whoever compares many periods, or knows most of the others, can still work out much, and no noise is added. The app says "sums", and never "anonymous".

---

## 8. Limits, held against the ledger

| Limit | Where it bites | Result |
|---|---|---|
| A row, 4,096 bytes | `Contribution` < 400; `Poll` with a body of 1,536 and 256 options of 3 bytes < 2,700; values of 1,024 numbers 3,075; `bits` for 16,384 inputs 2,048; the kem | fits, the kem in two rows. |
| A key, 64 bytes | `cast/<16>/<32>` 54 | fits. With a poll id of 32 bytes it wouldn't |
| An ask's input, 16 KiB | bid with a box some 4.5 KB; an electorate's way of 20 levels some 800 bytes; an electorate itself never | fits |
| Pays 16, gives 32 for an ask | 256 bidders | so they claim, 8 at a time |
| Shown 384 KiB, 64 rows, 16 parts | 12 boxes: 12 rows; fills: 3 rows | fits, with `roots:he` at `f + 1` |
| Told 1,000 instructions a byte, by the book and each contract | a bid with a box: some 900 units; fills of 256: some 1,400 **[est.]** | a plain payment counts 2,093. `maxFuel` stands at 800,000 in the suites |
| `zk_verify`, 64 instructions a byte and the check | 2 MiB: 13,400 units and up to 4,000 more, on every replica, for each vote | allowed, and not done. Keyholders check. **The voter's device checks its own proof before it sends it** |
| `EVIDENCE` 512 KiB a step | only on a checkable ledger | refused there (§1.4) |
| Ciphertexts that a key can add up (H §8.7) | `n = 7`, 256 options: 11,059. `n = 10`: 241, and 3,870 with 16 options. 256 bids: §5.2 | the kit looks at the roster's `n` before it opens a poll or an auction |
| Sum of weights 65,535, one weight 32,767 | §4.2 | a larger group scales its weights, which the kit does not do by itself |
| A key lives 30 days | `voteMs` ≤ 21 days and `giveUpMs` | 9 days are left to count |

---

## 9. The kit

`packages/kit/src/{he,ballot,stats,auction,solvers}.ts`; the runtime has the one thing that needs a log. Everything that decides is in the contracts.

```ts
// he.ts
export interface HeDomain {
  readonly domain: string
  epoch(atMs: bigint): Promise<HeEpochRow | null>
  key(kid: Bytes32): Promise<{ pkid: Bytes32; publicKey: Uint8Array; endsMs: bigint } | null>
  /** Rows of `he` under a root that f + 1 seats signed, ready to go with an entry. Null: not there yet, and never an answer. */
  show(rows: readonly HeRow[]): Promise<Shown | null>
  want(domain: string, endMs: bigint): Promise<void>
  unseal(kems: readonly Uint8Array[]): Promise<void>          // 8 in an entry
  health(): Promise<{ ok: boolean; why: 'no_epoch' | 'roster_differs' | 'seats_away' | null }>
}
export const openHe: (ledger: LedgerSession, domain?: string) => HeDomain

/** Makes the ciphertext and its proof on this device, checks it, and puts both into content that the entry declares. */
export const contribute: (he: HeDomain, o: { kid: Bytes32; values: Int32Array; predicate: Predicate; ctx: Bytes32
  onProgress?: (part: number) => void; signal?: AbortSignal }) => Promise<{ input: ContributionInput; content: readonly string[] }>
export const sealBox: (he: HeDomain, o: { endMs: bigint; ctx: Uint8Array; plain: Uint8Array }) => Promise<BoxInput>

/** What every number from keyholders comes as, so that no app can show it without its word. */
export interface OnTheirWord<T> { readonly value: T; readonly word: { eid: Bytes32; seats: readonly { id: Bytes32; name?: string }[]; need: number; dissent: number } }

// ballot.ts
export const newBallot: (o: BallotRules) => Contract
export const openPoll, castVote, closePoll, countPoll, lapsePoll, carryPoll, clearPoll      // each gives an `Asking`
export const electorateOf: (voters: readonly { who: Bytes32; weight: bigint }[]) => { voters: Voters; wayOf(who: Bytes32): Way }
export const pollAt: (read: ReadRow, ballot: Bytes32, poll: Uint8Array) => Promise<PollView | null>
export type PollView = { stage: 'open' | 'counting' | 'lapsed' } & PollFacts | { stage: 'counted'; tally: OnTheirWord<readonly bigint[]>; passed: boolean } & PollFacts
export const secretBoard: (o: { members: readonly Member[]; … }) => { ballot: Contract; account: Contract }    // an `account` whose member is the ballot
export const BALLOT_MAX_VOTERS = 1_000

// auction.ts
export const openAuction: (o: ({ mode: 'sealed_fills' } & CurveTerms) | ({ mode: 'sealed_bids' } & RoundTerms)) => Opening
export const bidCurve: (he: HeDomain, auction: CurveAuction, o: { points: readonly { upTo: bigint; quantity: bigint }[]; budget: bigint; deposit?: bigint }) => Promise<Asking>
export const nextStep: (he: HeDomain, auction: Bytes32) => Promise<Asking | null>        // what anybody can do now: close, look, settle, claim, give up

// stats.ts
export const newStats, give, closePeriod, countPeriod, released: …                       // released: OnTheirWord<StatsOut>
```

- **`HeWorker`** (`packages/runtime/src/he-worker.ts`) does by itself on any member's device what anybody may do: `close`, `HeWant`, `HeUnseal`, `count`, `look`, `settle`, `clearRound`, and the claims of its own accounts. It is the courier's way: first who it is about, others after a while that follows from their id. It looks at the state first, so none goes in twice.
- **The review** (`review.ts`, and the approval window) says for a vote *"You vote in secret on …. These 7 count: …. Any 3 of them together could read it."* and what was chosen, out of the plaintext that this device sealed. It refuses to ask for a signature on a contribution that it didn't make. The line is not to be left out by an app.
- `commitAuctionBid`, `revealAuctionBid` and their like for `solvers` go. So do the reveal reminders.
- **Keyholders** run Chronolog's `he-keyholder`. The ledger adds nothing to it. `packages/runtime/src/profiles.ts` gets `keyholders?: { n: 4 | 7 | 10; seats }` in its presets, which makes the domain, its binding and `roots:he`. **Who they are isn't decided** (H §18, R1). This preset is for the case that governance names them. *The owner said "never a fixed list of operators" of ku.* Here they decide nothing about money, and can be exchanged by an open vote at each epoch, but a few they are.

---

## 10. Tests

| Suite | What it shows |
|---|---|
| `crates/contract` unit tests of `he.rs` | `kid`, `window_lid`, `jobRef`, `domainId`, `boxId` and the predicates' bytes against vectors from H's Python reference; `unbox` against vectors of its own |
| `conformance/he-shown.test.ts` | a result counts only as `SelfDomain` of the named domain: not as `Source`, `Log`, `None`, not of a sibling with another name, another table, another job, an older `kid`. Absent: `NOT_YET` in each contract, at each step |
| `conformance/he-trust.test.ts`, on a real log | a root signed by `f` seats is refused (`shown:word`); one by `f + 1` goes; after a step of the signers the old one is refused and signed anew; a list `roots:he` that differs from the roster shows in `health` |
| `packages/kit/src/ballot.test.ts` | the table of §4.3, each refusal by its number; a second vote takes the first one's place; a voter with another's weight; a smaller total than the root's; the same plan carried twice, another plan, too late; `lapse` and then the result; a board that pays by `secretBoard`, without a change in `account` |
| `ballot-attacks.test.ts` | a copied ciphertext and proof (left out, and the tally stays right); content that wasn't declared (`NOT_DECLARED`); a tally that can't be (`INCONSISTENT`); `fewest − 1` votes |
| `packages/kit/src/curve-auction.test.ts` | every curve of a small grid against a clearing in the clear, in TypeScript; sold out to the unit, not sold out, ties at `p*`, one bidder, the highest level, `probes` 1, 3, 15; claims in each order, and after the rows of `he` are gone; nobody settles in time: everybody's money back, and no settling after that; one false number of each kind gives everybody's money back |
| `auction.test.ts`, `solvers.test.ts` | as now, with boxes: one step, a copied box, an empty one, more than `f` seats away; refused at the entry: another window, another epoch, a value of `q` or more in the `kem`. The suites for reveals go with them |
| `stats.test.ts` | limbs at their edge; `TOO_CLOSE` with one more and one fewer; two asks in a period |
| `conformance/deciding-parity.test.ts` | `tally::decide` and Chronolog's `deciding.ts` say the same of every small electorate, and of random large ones |
| `conformance/changes.test.ts` | a `SelfDomain` part on a ledger with `home` is `import:not_checkable`; the watch refuses a step that has one, also where both domains have one name |
| `formal/tla/SealedRound.tla` | window, late entries, `HeWant`, reveal, unseal, clear, void. *Never:* a box open while an offer can still be dated before the end; both cleared and voided. *Mutant:* a seat that reveals before the window is closed has to break it |
| `formal/tla/Poll.tla` | with `f` seats lying and `f` away: at most one tally; lapsed is never passed; with `2f + 1` honest ones it is counted, unless given up first |
| `packages/runtime/src/he.e2e.test.ts` | two logs, 4 seats, real keys: a poll of 5 that changes the board's payee; an auction of 6 with fills alone; a secret vote on a rule of the log; then one of each with a seat that lies |

In the suites without a log, `he-seal` proofs are replaced by a fixture that says which contributions are valid (`he.fixture.ts`). The end-to-end suite makes real ones, and its time is written into [COSTS.md](COSTS.md). Lean's kernel needs nothing new: a contract is a given function there, and the book doesn't change.

---

## 11. What this brings to Namlu

Read in `/home/werg/namlu` on 2027-01-01.

1. **The fund's votes are not secret, and the page says they are.** `fund.ballots` has `(round, person, entry)` in the clear (`services/fiat/migrations/002_fund.sql`). The page tells voters: *"Nobody is shown what you voted for."* (`services/api/src/dollars.ts:349`.) True is that no page shows it: the role `api` may not read the column `entry`. Whoever administers the database can, and so can anybody with a backup, for good.
   - **Now, without any of this:** say so on the page, and once a round is counted keep the counts and drop `entry`.
   - **Then:** a round is a poll without a body on ku's ledger, `options` the projects, `picks: 1`, weight 1. Who may vote is a tree that Namlu publishes when voting begins, by its rules as now (`vote_account_days`, `vote_subscribers`); Namlu answers for that list, and everybody can see whether they are on it. People can change their vote until the end. `vote_min_ballots` is `least`. The winners follow from the public tally by the rule in `fund.tick`, and the fund's members sign as today.
   - **Only worth it if Namlu doesn't hold `f + 1` seats.** Else the promise is as it was. The page names them.
   - **Waits for H §9.4's measurement:** a voter in a browser on a phone has to make a proof. If that takes minutes, this stays off, and the corrected sentence stands.
2. **The treasury's board** votes as `secretBoard`, where members shouldn't have to face each other. The objection of three days is the `waitMs` of the account and stays open and signed.
3. **Ku sold or bought back by the lot** in a `curve_auction`: bidders show one another nothing but what they got.
4. **Numbers about Spaces and payments** that operators look at per person today can come as `stats` of at least `fewest` people, where people's devices give them.
5. **Solvers' offers in one step:** no reminder and no forfeit for an app that was closed.

---

## 12. In which order

| | Step | Waits for | Deletes | Done when |
|---|---|---|---|---|
| **1** | Chronolog's: the `he` program, `declared`, the preset with `roots:he` (H phase 1c) | the crate, which is there but for `begins` | – | a made-up result is shown to a contract on a real log |
| **2** | `he.rs`, *the refusal of §1.4 is built* | 1 | – | `he-shown`, `he-trust`, `changes` |
| **3** | One-step offers | H phase 2 | both reveal steps, two hash tags, `revealEndMs`, `openEndMs` | `SealedRound`, and the two suites |
| **4** | `tally`, `ballot`, `secretBoard` | H phases 3a to 3c | – | the laws, and a board that pays by a secret vote |
| **5** | `secret` in `chronolog/votes` | 4 | – | a secret vote on a rule of a real log |
| **6** | `stats` | 4 | – | its laws |
| **7** | `auction::curve`, `curve_auction` | 4 | – | its laws, and an auction of 256 |
| **8** | Namlu's fund | 4, and the measurement | `fund.ballots.entry` | a round on ku's ledger |

Step 3 needs no proof system and no computation key, and comes first for that reason. Nothing of steps 4 to 8 is offered for anything of value before H's phase 0 is answered, its attacks (H §16.4) fail and R1 is decided.

Other specs, each in the commit of its step: 01 §2 and `AGENTS.md` (§1.3); 04 §7 (the contracts, their bases and laws); 06 §1 (`ShownPart.of` has the kind `self`, which the code has and the text doesn't); 26 §3.2, §3.4 and §4.2; 27 §2.2, which this answers; 28 §8, the row "Sealed offers in one step"; `scripts/check-all.ts` with the two models.

## 13. For the owner to look at

1. **Who the keyholders are** (§9; H §18, R1). Open. Either governance names a few, or there is no fixed list, and then this waits for a scheme for large groups. The contracts here name no seat and would stay.
2. **Secret votes on rules, but open ones on who counts** (§4.6). Open.
3. *Settled:* the ledger isn't `sealable` (§6.1). H says the same now.
4. *Settled:* on checkable ledgers every shown part that isn't home's is refused (§1.4).
