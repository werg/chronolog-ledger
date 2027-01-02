//! Canonical state schema, keys, error codes, and tree/set/epoch helpers for `admission`.
use admission_rules::{
    epoch_of, is_counted, is_seasoned, is_tenured, matured_buckets, snapshot, BondState,
    FillingDelta, PlaceState, VoucherVerdict, LAYERS, MAX_BRANCHES, MAX_DEPTH, MIN_MEAN, Q,
};
use contract::{
    choice, decode, encode, names, prefixed, record, Amount, Id, No, PathStep, Question,
    ShownFrom, State, MALFORMED,
};
use std::rc::Rc;

// ---- Fixed protocol constants (§1.2, §4.1, §4.2, §6.4) ----

/// Minimum number of founders required in a fresh opening and before admissions open (§1.2, §6.4).
pub const MIN_FOUNDERS: usize = 7;
/// Maximum open named challenges per counted place (§4.1).
pub const MAX_OPEN_CHALLENGES: u32 = 3;
/// Number of Z2 unnamed challenge slots per counted seat per epoch (`0..3`; §5.4).
pub const MAX_ZK_SLOTS: u16 = 3;
/// Maximum rows imported in one `import` call (matches `book::ask::MAX_OF_ASK`).
pub const MAX_IMPORT_BATCH: usize = 16;
/// Maximum path steps in a configured `Judge.prefix` or `ZkConfig.anchor_path`.
pub const MAX_PATH_STEPS: usize = 16;
/// Challenge expiration window: 26 weeks in milliseconds (§4.2, §6.4).
pub const EXPIRE_MS: u64 = 26 * 7 * 86_400_000;
/// Minimum notice for `succeed`: 14 days in milliseconds (§6.4).
pub const SUCCEED_NOTICE_MS: u64 = 14 * 86_400_000;
/// Wait before `resume` may cancel a stalled `closing` state: 7 days in milliseconds (§6.4).
pub const RESUME_WAIT_MS: u64 = 7 * 86_400_000;
/// Chronolog `zk-seat` sentinel meaning an optional age bound was not asked (`0xffff_ffff`).
pub const ZK_NOT_ASKED: u64 = 0xffff_ffff;

// ---- Refusal codes (`no:<n>`) ----

pub const NOT_ALLOWED: No = No(3);
pub const CAN_BE_FROZEN: No = No(4);
pub const ENDED: No = No(5);
pub const IMPORTING: No = No(6);
pub const NO_PLACE: No = No(7);
pub const WHO_TAKEN: No = No(8);
pub const KEY_TAKEN: No = No(9);
pub const CANNOT_VOUCH: No = No(10);
pub const TOO_DEEP: No = No(11);
pub const PAYS_TOO_LOW: No = No(12);
pub const EPOCH_NOT_MOVED: No = No(13);
pub const NOTHING_TO_DO: No = No(14);
pub const CANNOT_LEAVE: No = No(15);
pub const NOT_ORPHAN: No = No(16);
pub const ALREADY_CONFIRMED: No = No(17);
pub const CANNOT_CHALLENGE: No = No(18);
pub const NOT_COUNTED: No = No(19);
pub const TOO_MANY_CHALLENGES: No = No(20);
pub const DEPOSIT_TOO_LOW: No = No(21);
pub const ZK_DISABLED: No = No(22);
pub const BAD_ZK: No = No(23);
pub const OLD_ZK_ROOT: No = No(24);
pub const MARK_USED: No = No(25);
pub const BAD_JUDGE: No = No(26);
pub const NOT_FINAL: No = No(27);
pub const STALE_ROOT: No = No(28);
pub const NOT_FOUND: No = No(29);
pub const ALREADY_TAKEN: No = No(30);
pub const NO_CASE: No = No(31);
pub const CASE_MISMATCH: No = No(32);
pub const CANNOT_ANSWER: No = No(33);
pub const ALREADY_PAID: No = No(34);
pub const PAY_OVER_CAP: No = No(35);
pub const POOL_SHORT: No = No(36);
pub const TOO_EARLY: No = No(37);
pub const BAD_VERDICT: No = No(38);
pub const KEY_MISMATCH: No = No(39);
pub const CANNOT_REKEY: No = No(40);
pub const NOT_READY: No = No(41);
pub const BASE_STEP_TOO_LARGE: No = No(42);
pub const OVERFLOW: No = No(43);
pub const OVERPAID: No = No(44);
pub const CANNOT_RETURN: No = No(45);
pub const TOO_FEW_FOUNDERS: No = No(46);
pub const TOO_LATE: No = No(47);
pub const WRONG_DECISION: No = No(48);
pub const CLOSING: No = No(49);
pub const NOT_CLOSING: No = No(50);
pub const ALREADY_APPEALED: No = No(51);

// ---- Singleton meta row keys (not counted in `tree.rows` and not imported via `import`) ----


// ---- Wire & state schema ----

names! {
    PlaceStatus {
        Live = "live",
        Dormant = "dormant",
        Lapsed = "lapsed",
        Left = "left",
        Struck = "struck",
    }
}
impl PlaceStatus {
    pub fn to_rules(self) -> PlaceState {
        match self {
            Self::Live => PlaceState::Live,
            Self::Dormant => PlaceState::Dormant,
            Self::Lapsed => PlaceState::Lapsed,
            Self::Left => PlaceState::Left,
            Self::Struck => PlaceState::Struck,
        }
    }
    pub fn from_rules(s: PlaceState) -> Self {
        match s {
            PlaceState::Live => Self::Live,
            PlaceState::Dormant => Self::Dormant,
            PlaceState::Lapsed => Self::Lapsed,
            PlaceState::Left => Self::Left,
            PlaceState::Struck => Self::Struck,
        }
    }
}

names! {
    BondStatus {
        Held = "held",
        Back = "back",
        Slashed = "slashed",
    }
}
impl BondStatus {
    pub fn to_rules(self) -> BondState {
        match self {
            Self::Held => BondState::Held,
            Self::Back => BondState::Back,
            Self::Slashed => BondState::Slashed,
        }
    }
    pub fn from_rules(s: BondState) -> Self {
        match s {
            BondState::Held => Self::Held,
            BondState::Back => Self::Back,
            BondState::Slashed => Self::Slashed,
        }
    }
}

names! {
    VerdictOutcome {
        Struck = "struck",
        Stays = "stays",
        Silent = "silent",
        Answered = "answered",
    }
}

names! {
    VoucherTag {
        Fair = "fair",
        Careless = "careless",
        Complicit = "complicit",
        None = "none",
    }
}
impl VoucherTag {
    pub fn to_rules(self) -> VoucherVerdict {
        match self {
            Self::Fair => VoucherVerdict::Fair,
            Self::Careless => VoucherVerdict::Careless,
            Self::Complicit => VoucherVerdict::Complicit,
            Self::None => VoucherVerdict::None,
        }
    }
}

names! {
    PayRole {
        Inspector = "inspector",
        Juror = "juror",
        Random = "random",
    }
}

names! {
    /// Outcome recorded at `decided/<n>` once governance decision `n` is consumed (§6.4).
    DecisionStatus {
        Done = "done",
        Void = "void",
    }
}

choice! {
    /// Where surplus pool fees above `poolMost` go when `spill` runs (§3.1, §3.2, §6.4).
    Sink {
        Account = "account" as "To an account" { owner: Id = "owner" },
        Destroy = "destroy" as "Destroyed" {},
    }
}

choice! {
    /// Claim asserted by a challenge or inspection (§4.1).
    Ground {
        Nobody = "nobody" as "There is no such person" {},
        Double = "double" as "The same person has another place" { other: u32 = "other" as "The other place" (row "place/") },
        Taken = "taken" as "Somebody else uses the place" {},
        Name = "name" as "The name is wrong" {},
    }
}

choice! {
    /// Who authorizes a challenge: a named counted place or a Z2 seat proof (§4.1, §5.4).
    Challenger {
        Named = "named" as "By a member who is named" { place: u32 = "place" as "Their place" (row "place/") },
        Zk = "zk" as "By a member who stays unnamed" { slot: u16 = "slot" },
    }
}

record! {
    /// One founder named in the opening or by a governance `founder` decision (§1.2, §6.4).
    FounderOpening {
        key: Id = "key" as "The key",
        who: Id = "who" as "The account that is paid",
        card: Id = "card" as "The card",
    }
}

record! {
    /// Pending founder offer stored at `founder/<who>` until claimed by `found` (§1.2, §6.4).
    FounderOffer {
        key: Id = "key" as "The key",
        card: Id = "card" as "The card",
        opening: bool = "opening",
        until_epoch: u32 = "untilEpoch" as "It is kept until this epoch begins",
    }
}

record! {
    /// Maximum pool payout per role per case (`pay` ask; §4.3, §6.4).
    PayCaps {
        juror: Amount = "juror" as "At most for a juror",
        random: Amount = "random" as "At most for a juror drawn by lot",
        inspector: Amount = "inspector" as "At most for an inspector",
    }
}

record! {
    /// Authenticated governance source (`ShownFrom` + state-tree path prefix) for verdicts,
    /// first decisions, inspections, payouts, and ordered decisions (§4.2, §4.5, §6.4).
    Judge {
        of: ShownFrom = "of",
        prefix: Vec<PathStep> = "prefix",
    }
}

record! {
    /// Configuration for zero-knowledge Z2 unnamed challenges over the log's `seats` (§5.4, §6.4).
    ZkConfig {
        of: ShownFrom = "of",
        verifier: Rc<str> = "verifier",
        anchor_path: Vec<PathStep> = "anchorPath",
        max_root_age_ms: u64 = "maxRootAgeMs" (span),
        counted_cohort_mask: u64 = "countedCohortMask",
    }
}

record! {
    /// Immutable opening parameters hashed into the contract account id (§6.4).
    Opening {
        zk: Option<ZkConfig> = "zk",
        pay: PayCaps = "pay" as "What a case may pay",
        base: Amount = "base" as "The least fee" (sum "asset"),
        sink: Sink = "sink" as "Where fees go that the pool has no room for",
        asset: Id = "asset" as "Fees and bonds are paid in" (asset),
        judge: Judge = "judge" as "Whose decisions count",
        epoch_ms: u64 = "epochMs" as "How long an epoch is" (span),
        founders: Vec<FounderOpening> = "founders" as "The first members",
        pool_most: Amount = "poolMost" as "At most so much in the pool" (sum "asset"),
        predecessor: Option<Id> = "predecessor" as "The contract that it follows",
        config_notice_ms: u64 = "configNoticeMs" as "How long a change is announced" (span),
    }
}

record! {
    /// Live contract configuration stored under `b"config"`.
    Config {
        zk: Option<ZkConfig> = "zk",
        pay: PayCaps = "pay",
        base: Amount = "base" as "The least fee" (sum "asset"),
        sink: Sink = "sink",
        asset: Id = "asset" as "Fees and bonds are paid in" (asset),
        judge: Judge = "judge",
        begun_ms: u64 = "begunMs" (time),
        epoch_ms: u64 = "epochMs" (span),
        pool_most: Amount = "poolMost" (sum "asset"),
        base_epoch: u32 = "baseEpoch",
        base_epoch_start: Amount = "baseEpochStart",
        config_notice_ms: u64 = "configNoticeMs" (span),
    }
}

record! {
    /// Global tree snapshot and counters stored under `b"tree"` (§6.4).
    TreeState {
        x: u64 = "x",
        rows: u32 = "rows",
        epoch: u32 = "epoch",
        means: Vec<u64> = "means",
        places: u32 = "places",
        branches: u32 = "branches",
        max_depth: u16 = "maxDepth",
        last_decision: u32 = "lastDecision",
        next_branches: u32 = "nextBranches",
        judge_through_ms: u64 = "judgeThroughMs" (time),
    }
}

record! {
    /// Segregated accounting buckets stored under `b"money"` (Law 1: `balance >= bonds + deposits + pool`).
    MoneyState {
        pool: Amount = "pool" (sum "config:asset"),
        bonds: Amount = "bonds" (sum "config:asset"),
        deposits: Amount = "deposits" (sum "config:asset"),
    }
}

impl MoneyState {
    pub fn total(&self) -> Option<u128> {
        self.bonds.low().checked_add(self.deposits.low())?.checked_add(self.pool.low())
    }
}

record! {
    /// Written under `b"closing"` by a `succeed` decision while awaiting `finish` + `release` or `resume` (§6.4).
    ClosingState {
        next: Id = "next" as "The contract that goes on",
        since_ms: u64 = "sinceMs" (time),
    }
}

record! {
    /// Written under `b"ended"` when `release` pays out and closes this contract instance (§6.4).
    EndedState {
        at_ms: u64 = "atMs" (time),
        next: Id = "next" as "The contract that goes on",
        total: Amount = "total" (sum "config:asset"),
    }
}

record! {
    /// Present under `b"importing"` while a successor contract copies rows from its closing predecessor (§6.4).
    ImportState {
        from: Id = "from",
        imported_rows: u32 = "importedRows",
    }
}

record! {
    /// Value of `sets/{admitted,counted,tenured}/<key>` read by Chronolog's set source (§6.3).
    SetEntry {
        place: u32 = "place" as "The place" (row "place/"),
        since_minute: u32 = "sinceMinute",
    }
}

record! {
    /// Row stored at `place/<u32 be>` (§1.4, §3.3, §3.3.1, §4.1).
    Place {
        fee: Amount = "fee" as "The fee that was paid" (sum "config:asset"),
        key: Id = "key" as "The key",
        who: Id = "who" as "The account that is paid",
        bond: Amount = "bond" as "The bond" (sum "config:asset"),
        card: Id = "card" as "The card",
        case: Option<Id> = "case" as "The case that is open" (row "case/"),
        open: u32 = "open",
        size: u32 = "size",
        depth: u16 = "depth",
        epoch: u32 = "epoch",
        guard: Option<u32> = "guard" (row "place/"),
        state: PlaceStatus = "state",
        branch: u16 = "branch",
        orphan: bool = "orphan",
        voucher: Option<u32> = "voucher" as "Who vouched" (row "place/"),
        bond_epoch: u32 = "bondEpoch",
        bond_state: BondStatus = "bondState",
        complicit: bool = "complicit",
        confirmed: bool = "confirmed",
        left_epoch: Option<u32> = "leftEpoch",
        barred_until: u32 = "barredUntil",
        silent_since: Option<u32> = "silentSince",
        cleared_until: u32 = "clearedUntil",
        admitted_minute: u32 = "admittedMinute",
        open_challenges: u32 = "openChallenges",
        opening_founder: bool = "openingFounder",
        penalized_until: u32 = "penalizedUntil",
    }
}

record! {
    /// Open challenge or inspection case stored at `case/<id>` (§4.1, §4.2).
    CaseRecord {
        text: Option<Id> = "text",
        payer: Option<Id> = "payer" as "Who paid the deposit",
        place: u32 = "place" as "The place" (row "place/"),
        ground: Ground = "ground",
        deposit: Amount = "deposit" as "The deposit" (sum "config:asset"),
        appealed: bool = "appealed" as "Somebody has appealed",
        opened_ms: u64 = "openedMs" (time),
        reported: bool = "reported",
        challenger: Option<u32> = "challenger",
    }
}

record! {
    /// Row shown from `judge` at `[...prefix, "cases", caseId]` (§4.5, §6.4).
    ShownVerdict {
        card: Option<Id> = "card",
        place: u32 = "place" as "The place" (row "place/"),
        round: u16 = "round",
        ground: Ground = "ground",
        new_key: Option<Id> = "newKey",
        new_who: Option<Id> = "newWho",
        final_ms: u64 = "finalMs",
        outcome: VerdictOutcome = "outcome",
        voucher: VoucherTag = "voucher",
        frivolous: bool = "frivolous",
    }
}

record! {
    /// Row shown from `judge` at `[...prefix, "first", caseId]` for paid challenger appeal (§4.2, §6.4).
    ShownFirstDecision {
        place: u32 = "place",
        outcome: VerdictOutcome = "outcome",
        decided_ms: u64 = "decidedMs",
        frivolous: bool = "frivolous",
        appeal_until_ms: u64 = "appealUntilMs",
    }
}

record! {
    /// Row shown from `judge` at `[...prefix, "inspect", caseId]` (§6.4).
    ShownInspect {
        place: u32 = "place" as "The place" (row "place/"),
        ground: Ground = "ground",
        issued_ms: u64 = "issuedMs",
    }
}

record! {
    /// Row shown from `judge` at `[...prefix, "pay", caseId, to]` (§6.4).
    ShownPay {
        to: Id = "to",
        case: Id = "case",
        role: PayRole = "role",
        amount: Amount = "amount",
    }
}

record! {
    /// Parameter updates carried by `DecisionWhat::Config` (§6.4).
    ConfigPatch {
        zk: Option<ZkConfig> = "zk",
        pay: Option<PayCaps> = "pay",
        base: Option<Amount> = "base",
        sink: Option<Sink> = "sink",
        judge: Option<Judge> = "judge",
        clear_zk: bool = "clearZk",
        pool_most: Option<Amount> = "poolMost",
        config_notice_ms: Option<u64> = "configNoticeMs",
    }
}

choice! {
    /// Payload of a numbered governance decision at `[...prefix, "decision", n (4B be)]` (§6.4).
    DecisionWhat {
        Config = "config" { patch: ConfigPatch = "patch" },
        Founder = "founder" { founder: FounderOpening = "founder" },
        Succeed = "succeed" { next: Id = "next" },
    }
}

record! {
    /// Row shown from `judge` at `[...prefix, "decision", n (4B be)]` (§6.4).
    ShownDecision {
        what: DecisionWhat = "what",
        decided_ms: u64 = "decidedMs",
    }
}

choice! {
    /// Asks accepted by the `admission` contract (§6.4, §3.2, §3.3.1, §4.2).
    Wish {
        Admit = "admit" as "Vouch for a new member and pay the fee and the bond" {
            pays: Amount = "pays" as "So much is paid for fee and bond" (sum "config:asset"),
            key: Id = "newKey" as "The key of the new member",
            who: Id = "newWho" as "The account that gets the bond back",
            voucher: u32 = "voucher" as "Who vouches" (row "place/"),
            card: Id = "cardHash" as "The card of the new member"
        },
        Turn = "turn" as "Bring the epoch up to date" {},
        Settle = "settle" as "Give back a bond that has waited long enough" { place: u32 = "place" as "The place" (row "place/") },
        Leave = "leave" as "Give up a place" { place: u32 = "place" as "The place" (row "place/") },
        Return = "return" as "Come back to a place that was given up" { place: u32 = "place" as "The place" (row "place/") },
        Mark = "mark" as "Say that somebody is still there" { place: u32 = "place" as "The place" (row "place/") },
        Adopt = "adopt" as "Look after a place whose voucher is gone" {
            pays: Amount = "pays" as "So much is paid as a bond" (sum "config:asset"),
            guard: u32 = "guard" as "Who looks after it" (row "place/"),
            place: u32 = "place" as "The place" (row "place/")
        },
        Fund = "fund" as "Give money to the pool" { amount: Amount = "amount" as "How much" (sum "config:asset") },
        Spill = "spill" as "Send on what the pool has no room for" {},
        Challenge = "challenge" as "Challenge a place, with a deposit" {
            pays: Amount = "pays" as "So much is paid as a deposit" (sum "config:asset"),
            text: Id = "text" as "The hash of the reasons",
            payer: Id = "payer" as "Who gets the deposit back",
            place: u32 = "place" as "The place" (row "place/"),
            ground: Ground = "ground" as "Why",
            by: Challenger = "sender" as "Who challenges"
        },
        Verdict = "verdict" as "Carry out a verdict" { case: Id = "caseId" as "The case" (row "case/") },
        Appeal = "appeal" as "Appeal against a first decision, with a deposit" {
            pays: Amount = "pays" as "So much is paid as a deposit" (sum "config:asset"),
            case: Id = "caseId" as "The case" (row "case/")
        },
        Inspect = "inspect" as "Open an inspection" { case: Id = "caseId" as "The name of the case" },
        Pay = "pay" as "Pay somebody who worked on a case" { payee: Id = "payee" as "Who is paid", case: Id = "caseId" as "The case" },
        Expire = "expire" as "Close a case that nobody decided" { case: Id = "caseId" as "The case" (row "case/") },
        Rekey = "rekey" as "Give a place another key" {
            place: u32 = "place" as "The place" (row "place/"),
            case: Id = "caseId" as "The case that decided it",
            key: Id = "newKey" as "The new key",
            who: Id = "newWho" as "The account that is paid from then on"
        },
        Decide = "decide" as "Carry out the next decision of those who govern" { n: u32 = "number" as "Which decision, by its number" },
        Found = "found" as "Take a place that was kept for a founder" { who: Id = "founder" as "The account of the founder" (row "founder/") },
        Release = "release" as "Hand all the money over to the contract that goes on" {},
        Resume = "resume" as "Go on here, since the other contract did not take over" {},
        Import = "import" as "Copy rows from the contract before this one" { keys: Vec<Rc<[u8]>> = "rowKeys" },
        Finish = "finish" as "End the copying" {},
        PruneMark = "pruneMark" as "Drop a mark that has run out" { mark: Id = "mark" as "The mark" (row "mark/") },
    }
}

// ---- Key builders (every key <= 46 bytes <= MAX_KEY_BYTES 64) ----

contract::rows! { pub ROWS;
    CONFIG_KEY = "config": Config as "How it is set",
    TREE_KEY = "tree": TreeState,
    MONEY_KEY = "money": MoneyState as "What it holds",
    ENDED_KEY = "ended": EndedState as "It has ended",
    IMPORTING_KEY = "importing": ImportState,
    CLOSING_KEY = "closing": ClosingState as "It is being handed over",
    place_key(u32) = "place/": Place as "A place",
    who_key(id) = "who/": u32 as "The place of an account",
    key_key(id) = "key/": u32 as "The place of a key",
    _(rest) = "kid/": () as "Who was vouched for by whom",
    _(rest) = "layer/": Vec<u32>,
    _(rest) = "fresh/": Vec<u32>,
    case_key(id) = "case/": CaseRecord as "A case that is open",
    taken_key(id) = "taken/": u64 as "A case that was decided",
    rekeyed_key(id) = "rekeyed/": u64 as "A case that gave a place another key",
    decided_key(u32) = "decided/": DecisionStatus as "A decision that was carried out, or came to nothing",
    founder_key(id) = "founder/": FounderOffer as "A place that is kept for a founder",
    tried_key(id) = "tried/": u32 as "A contract that did not take over",
    mark_key(id) = "mark/": u32 as "A seat that has challenged in this epoch",
    _(id) = "paid/": Amount as "Somebody who was paid for a case",
    set_admitted_key(id) = "sets/admitted/": SetEntry as "Somebody who has a place",
    set_counted_key(id) = "sets/counted/": SetEntry as "Somebody who counts",
    set_tenured_key(id) = "sets/tenured/": SetEntry as "Somebody who has counted for long",
}

pub fn kid_key(voucher: u32, place: u32) -> Vec<u8> {
    let mut k = Vec::with_capacity(12);
    k.extend_from_slice(b"kid/");
    k.extend_from_slice(&voucher.to_be_bytes());
    k.extend_from_slice(&place.to_be_bytes());
    k
}

pub fn layer_key(depth: u16) -> Vec<u8> {
    let mut k = Vec::with_capacity(7);
    k.extend_from_slice(b"layer/");
    k.push(depth as u8);
    k
}

pub fn fresh_key(slot: u32, depth: u16) -> Vec<u8> {
    let mut k = Vec::with_capacity(9);
    k.extend_from_slice(b"fresh/");
    k.push((slot % 4) as u8);
    k.push(b'/');
    k.push(depth as u8);
    k
}

pub fn paid_digest(case: &Id, to: &Id) -> Id {
    let mut pre = [0u8; 64];
    pre[..32].copy_from_slice(case);
    pre[32..].copy_from_slice(to);
    prefixed("chronolog-ledger/admission/paid/v1", &pre)
}

pub fn paid_key(case: &Id, to: &Id) -> Vec<u8> {
    let digest = paid_digest(case, to);
    let mut k = Vec::with_capacity(37);
    k.extend_from_slice(b"paid/");
    k.extend_from_slice(&digest);
    k
}

// ---- Deterministic digests (§5.4 Z2, §6.4) ----

/// Deterministic case id derived from `(tx_id, place)`.
pub fn challenge_case_id(tx: &Id, place: u32) -> Id {
    let mut pre = [0u8; 36];
    pre[..32].copy_from_slice(tx);
    pre[32..].copy_from_slice(&place.to_be_bytes());
    prefixed("chronolog-ledger/admission/case/v1", &pre)
}

/// Expected ZK `scope` for unnamed Z2 challenge slot `slot` (`0..3`) in `epoch` (§5.4).
pub fn challenge_scope(contract_id: &Id, epoch: u32, slot: u16) -> Id {
    let mut pre = [0u8; 37];
    pre[..32].copy_from_slice(contract_id);
    pre[32..36].copy_from_slice(&epoch.to_be_bytes());
    pre[36] = slot as u8;
    prefixed("chronolog-ledger/admission/challenge-scope/v1", &pre)
}

/// Expected ZK `purpose` binding an unnamed Z2 challenge to `(place, ground, text, payer)` (§5.4).
pub fn challenge_purpose(place: u32, ground: &Ground, text: &Id, payer: &Id) -> Id {
    let g_bytes = encode(ground);
    let mut pre = Vec::with_capacity(4 + 32 + 32 + g_bytes.len());
    pre.extend_from_slice(&place.to_be_bytes());
    pre.extend_from_slice(text);
    pre.extend_from_slice(payer);
    pre.extend_from_slice(&g_bytes);
    prefixed("chronolog-ledger/admission/challenge-purpose/v1", &pre)
}

pub fn minute_of(at_ms: u64) -> u32 {
    u32::try_from(at_ms / 60_000).unwrap_or(u32::MAX)
}

// ---- Validation helpers ----

pub fn validate_judge(j: &Judge) -> Result<(), No> {
    if matches!(j.of, ShownFrom::None {}) || j.prefix.is_empty() || j.prefix.len() > MAX_PATH_STEPS {
        return Err(MALFORMED);
    }
    Ok(())
}

pub fn validate_zk_config(z: &ZkConfig) -> Result<(), No> {
    if matches!(z.of, ShownFrom::None {})
        || z.verifier.is_empty()
        || z.anchor_path.is_empty()
        || z.anchor_path.len() > MAX_PATH_STEPS
        || z.counted_cohort_mask.count_ones() != 1
        || z.max_root_age_ms == 0
    {
        return Err(MALFORMED);
    }
    Ok(())
}

pub fn validate_pay_caps(p: &PayCaps) -> Result<(), No> {
    if !p.inspector.is_u128() || !p.juror.is_u128() || !p.random.is_u128() {
        return Err(MALFORMED);
    }
    Ok(())
}

pub fn validate_sink(s: &Sink, me: &Id) -> Result<(), No> {
    if matches!(s, Sink::Account { owner } if owner == me) {
        return Err(MALFORMED);
    }
    Ok(())
}

// ---- State accessors and invariants ----

/// Write a non-meta state row, maintaining `tree.rows` for exact succession verification.
pub fn set_row<T: contract::Cbor>(
    state: &mut State,
    tree: &mut TreeState,
    key: &[u8],
    val: &T,
) -> Result<(), No> {
    if !state.has(key) {
        tree.rows = tree.rows.checked_add(1).ok_or(OVERFLOW)?;
    }
    state.set(key, val)
}

/// Write raw bytes to a non-meta state row, maintaining `tree.rows`.
pub fn set_row_bytes(
    state: &mut State,
    tree: &mut TreeState,
    key: &[u8],
    val: &[u8],
) -> Result<(), No> {
    if !state.has(key) {
        tree.rows = tree.rows.checked_add(1).ok_or(OVERFLOW)?;
    }
    state.set_bytes(key, val)
}

/// Drop a non-meta state row if present, maintaining `tree.rows`.
pub fn drop_row(state: &mut State, tree: &mut TreeState, key: &[u8]) -> Result<(), No> {
    if state.has(key) {
        tree.rows = tree.rows.checked_sub(1).ok_or(MALFORMED)?;
        state.drop(key);
    }
    Ok(())
}

pub fn load_place(state: &State, id: u32) -> Result<Place, No> {
    state.get::<Place>(&place_key(id))?.ok_or(NO_PLACE)
}

pub fn save_place(state: &mut State, tree: &mut TreeState, id: u32, p: &Place) -> Result<(), No> {
    set_row(state, tree, &place_key(id), p)
}

pub fn load_layer(state: &State, key: &[u8], branches: usize) -> Result<Vec<u32>, No> {
    let mut row = state.get::<Vec<u32>>(key)?.unwrap_or_default();
    if row.len() < branches {
        row.resize(branches, 0);
    }
    Ok(row)
}

pub fn save_layer(
    state: &mut State,
    tree: &mut TreeState,
    key: &[u8],
    row: &[u32],
) -> Result<(), No> {
    if row.iter().all(|&v| v == 0) {
        drop_row(state, tree, key)
    } else {
        set_row(state, tree, key, &row.to_vec())
    }
}

/// Whether `p` is effectively an orphan right now: either already marked (`p.orphan`), or not
/// confirmed and backed by a struck or complicit voucher/guard (§3.3).
pub fn is_effectively_orphan(state: &State, p: &Place) -> Result<bool, No> {
    if p.voucher.is_none() {
        return Ok(false);
    }
    if p.orphan {
        return Ok(true);
    }
    if p.confirmed {
        return Ok(false);
    }
    let Some(poster_id) = p.guard.or(p.voucher) else {
        return Ok(false);
    };
    let poster = load_place(state, poster_id)?;
    Ok(admission_rules::child_bond_to_pool(poster.state.to_rules(), poster.complicit))
}

/// Synchronize `sets/counted/<key>` and `sets/tenured/<key>` for `place_id`.
/// Returns `true` if any set row was added or removed.
pub fn sync_sets(
    state: &mut State,
    tree: &mut TreeState,
    place_id: u32,
    p: &Place,
    at_ms: u64,
) -> Result<bool, No> {
    let current_epoch = tree.epoch;
    let eff_orphan = is_effectively_orphan(state, p)?;
    let st = p.state.to_rules();
    let is_founder = p.voucher.is_none();
    let want_counted = is_counted(st, p.epoch, current_epoch, is_founder, eff_orphan, p.penalized_until);
    let want_tenured = is_tenured(
        st,
        p.epoch,
        current_epoch,
        p.opening_founder,
        p.bond_state.to_rules(),
        eff_orphan,
        p.penalized_until,
    );
    let mut changed = false;
    let entry = SetEntry { place: place_id, since_minute: minute_of(at_ms) };

    let ck = set_counted_key(&p.key);
    let has_c = state.has(&ck);
    if want_counted && !has_c {
        set_row(state, tree, &ck, &entry)?;
        changed = true;
    } else if !want_counted && has_c {
        if state.get::<SetEntry>(&ck)?.is_some_and(|e| e.place == place_id) {
            drop_row(state, tree, &ck)?;
            changed = true;
        }
    }

    let tk = set_tenured_key(&p.key);
    let has_t = state.has(&tk);
    if want_tenured && !has_t {
        set_row(state, tree, &tk, &entry)?;
        changed = true;
    } else if !want_tenured && has_t {
        if state.get::<SetEntry>(&tk)?.is_some_and(|e| e.place == place_id) {
            drop_row(state, tree, &tk)?;
            changed = true;
        }
    }
    Ok(changed)
}

/// Drop `sets/counted/<key>` and `sets/tenured/<key>` if owned by `place_id`.
pub fn drop_counted_and_tenured(
    state: &mut State,
    tree: &mut TreeState,
    place_id: u32,
    key: &Id,
) -> Result<(), No> {
    let ck = set_counted_key(key);
    if state.get::<SetEntry>(&ck)?.is_some_and(|e| e.place == place_id) {
        drop_row(state, tree, &ck)?;
    }
    let tk = set_tenured_key(key);
    if state.get::<SetEntry>(&tk)?.is_some_and(|e| e.place == place_id) {
        drop_row(state, tree, &tk)?;
    }
    Ok(())
}

/// Drop `sets/admitted/<key>`, `sets/counted/<key>`, `sets/tenured/<key>` if owned by `place_id`.
pub fn drop_all_sets(
    state: &mut State,
    tree: &mut TreeState,
    place_id: u32,
    key: &Id,
) -> Result<(), No> {
    let ak = set_admitted_key(key);
    if state.get::<SetEntry>(&ak)?.is_some_and(|e| e.place == place_id) {
        drop_row(state, tree, &ak)?;
    }
    drop_counted_and_tenured(state, tree, place_id, key)
}

/// Adjust `size` on `target` and every ancestor, and adjust `layer` or `fresh` bucket count
/// for `target`'s `(depth, branch)` cell according to `delta` (Law 2).
pub fn adjust_filling(
    state: &mut State,
    tree: &mut TreeState,
    target: &mut Place,
    delta: FillingDelta,
) -> Result<(), No> {
    let inc = match delta {
        FillingDelta::Same => return Ok(()),
        FillingDelta::Enter => true,
        FillingDelta::Leave => false,
    };
    if inc {
        target.size = target.size.checked_add(1).ok_or(OVERFLOW)?;
    } else {
        target.size = target.size.checked_sub(1).ok_or(MALFORMED)?;
    }
    let mut cur = target.voucher;
    let mut steps: usize = 0;
    while let Some(anc_id) = cur {
        if steps >= MAX_DEPTH {
            return Err(MALFORMED);
        }
        let mut anc = load_place(state, anc_id)?;
        if inc {
            anc.size = anc.size.checked_add(1).ok_or(OVERFLOW)?;
        } else {
            anc.size = anc.size.checked_sub(1).ok_or(MALFORMED)?;
        }
        save_place(state, tree, anc_id, &anc)?;
        cur = anc.voucher;
        steps += 1;
    }

    let branches = tree.next_branches as usize;
    let branch_idx = usize::from(target.branch);
    if branch_idx >= branches {
        return Err(MALFORMED);
    }
    let seasoned = is_seasoned(target.epoch, tree.epoch, target.voucher.is_none());
    let lkey = if seasoned {
        layer_key(target.depth)
    } else {
        fresh_key(target.epoch % 4, target.depth)
    };
    let mut row = load_layer(state, &lkey, branches)?;
    if inc {
        row[branch_idx] = row[branch_idx].checked_add(1).ok_or(OVERFLOW)?;
    } else {
        row[branch_idx] = row[branch_idx].checked_sub(1).ok_or(MALFORMED)?;
    }
    save_layer(state, tree, &lkey, &row)
}

/// Execute an epoch turn from `tree.epoch` to `new_epoch > tree.epoch` (O(1) per layer, at most
/// 32 layers and 4 fresh buckets regardless of elapsed time; §6.4).
pub fn run_turn(
    state: &mut State,
    cfg: &mut Config,
    tree: &mut TreeState,
    new_epoch: u32,
) -> Result<(), No> {
    let matured = matured_buckets(tree.epoch, new_epoch);
    let mature_slots = [matured.b0, matured.b1, matured.b2, matured.b3];
    // Founders who took their places join `R` at the epoch turn (§1.2)
    tree.branches = tree.next_branches;
    let r = tree.branches as usize;
    if r > MAX_BRANCHES {
        return Err(MALFORMED);
    }
    if r == 0 {
        let mut means = vec![MIN_MEAN; LAYERS];
        means[0] = 0;
        tree.epoch = new_epoch;
        tree.x = Q;
        tree.means = means;
        cfg.base_epoch = new_epoch;
        cfg.base_epoch_start = cfg.base;
        state.set(TREE_KEY, tree)?;
        state.set(CONFIG_KEY, cfg)?;
        return Ok(());
    }
    let max_d = usize::from(tree.max_depth).min(MAX_DEPTH);

    let mut flat = vec![0u32; (max_d + 1) * r];
    // Layer 1 (founders): always seasoned
    let l1 = load_layer(state, &layer_key(1), r)?;
    let mut founders_live: u32 = 0;
    for b in 0..r {
        flat[r + b] = l1[b];
        founders_live = founders_live.saturating_add(l1[b]);
    }
    // Layers 2..=max_d: mature eligible fresh buckets into layer/<d>
    for d in 2..=max_d {
        let d_u16 = d as u16;
        let lk = layer_key(d_u16);
        let mut layer = load_layer(state, &lk, r)?;
        let mut layer_changed = false;
        for (slot_idx, &is_due) in mature_slots.iter().enumerate() {
            if !is_due {
                continue;
            }
            let fk = fresh_key(slot_idx as u32, d_u16);
            if let Some(fresh) = state.get::<Vec<u32>>(&fk)? {
                for b in 0..r.min(fresh.len()) {
                    if fresh[b] > 0 {
                        layer[b] = layer[b].saturating_add(fresh[b]);
                        layer_changed = true;
                    }
                }
                drop_row(state, tree, &fk)?;
            }
        }
        if layer_changed {
            save_layer(state, tree, &lk, &layer)?;
        }
        for b in 0..r {
            flat[d * r + b] = layer[b];
        }
    }

    let snap = snapshot(&flat, r, founders_live);
    tree.epoch = new_epoch;
    tree.x = snap.x;
    tree.means = snap.means.to_vec();
    cfg.base_epoch = new_epoch;
    cfg.base_epoch_start = cfg.base;
    state.set(TREE_KEY, tree)?;
    state.set(CONFIG_KEY, cfg)?;
    Ok(())
}

/// Advance the epoch if `at_ms` has moved past `tree.epoch`; returns `true` iff a turn ran.
pub fn maybe_turn(
    state: &mut State,
    cfg: &mut Config,
    tree: &mut TreeState,
    at_ms: u64,
) -> Result<bool, No> {
    let now = epoch_of(cfg.begun_ms, cfg.epoch_ms, at_ms, tree.epoch);
    if now > tree.epoch {
        run_turn(state, cfg, tree, now)?;
        Ok(true)
    } else {
        Ok(false)
    }
}

/// Read the raw bytes of an authenticated row from `judge` at `[...judge.prefix, ...suffix]`
/// under a final, non-regressing root (`through_ms >= tree.judge_through_ms`).
pub fn read_judge_raw<'a>(
    q: &'a Question,
    judge: &Judge,
    tree: &TreeState,
    suffix: &[PathStep],
) -> Result<(&'a [u8], u64), No> {
    let mut expected = Vec::with_capacity(judge.prefix.len() + suffix.len());
    expected.extend_from_slice(&judge.prefix);
    expected.extend_from_slice(suffix);

    let mut saw_source = false;
    let mut saw_unfinal = false;
    let mut saw_stale = false;
    for part in &q.shown {
        if part.zk.is_some() || part.of != judge.of {
            continue;
        }
        saw_source = true;
        let Some(through_ms) = part.through_ms else {
            saw_unfinal = true;
            continue;
        };
        if through_ms < tree.judge_through_ms {
            saw_stale = true;
            continue;
        }
        for row in &part.rows {
            if row.path == expected {
                let bytes = row.value.as_deref().ok_or(NOT_FOUND)?;
                return Ok((bytes, through_ms));
            }
        }
    }
    if !saw_source {
        Err(BAD_JUDGE)
    } else if saw_unfinal {
        Err(NOT_FINAL)
    } else if saw_stale {
        Err(STALE_ROOT)
    } else {
        Err(NOT_FOUND)
    }
}

/// Read and decode an authenticated row from `judge` at `[...judge.prefix, ...suffix]`.
pub fn read_judge_row<T: contract::Cbor>(
    q: &Question,
    judge: &Judge,
    tree: &TreeState,
    suffix: &[PathStep],
) -> Result<(T, u64), No> {
    let (bytes, through_ms) = read_judge_raw(q, judge, tree, suffix)?;
    let val: T = decode(bytes).map_err(|_| MALFORMED)?;
    Ok((val, through_ms))
}

/// Build the initial `TreeState` before any founders have signed `found` (`epoch = 0`).
pub fn initial_tree() -> TreeState {
    let mut means = vec![MIN_MEAN; LAYERS];
    means[0] = 0;
    TreeState {
        x: Q,
        rows: 0,
        epoch: 0,
        means,
        places: 0,
        branches: 0,
        max_depth: 1,
        last_decision: 0,
        next_branches: 0,
        judge_through_ms: 0,
    }
}
