//! What one ledger can establish itself about another by running its rules (Spec 07): that steps lead from
//! one state to another, or that a state refuses a transaction.
use crate::cbor::{decode, decode_part, encode};
use crate::entry::ShownEntry;
use crate::ids::{prefixed, DomainId, Id};
use crate::imports::{state_row_at, ShownFrom, ShownPart};
use crate::program::{Checkable, Config};
use crate::types::{IntentBody, SignedStatement, TransitionIntent};
use crate::{choice, record};
use alloc::{collections::BTreeSet, rc::Rc, vec::Vec};

record! { Home { log_id: Id = "logId", source: Option<Rc<str>> = "source", domain_id: DomainId = "domainId", } }
impl Home {
    /// Whether `of` names this home ledger (either directly by `[log, domain]` or by its configured source alias).
    pub fn matches(&self, of: &ShownFrom) -> bool {
        match of {
            ShownFrom::Log { log_id, domain_id } => *log_id == self.log_id && *domain_id == self.domain_id,
            ShownFrom::Source { name } => self.source.as_deref() == Some(&**name),
            ShownFrom::None {} => false,
        }
    }
}
/// Whether a shown part in a ledger with `rules` refers to the ledger `(here_log, here_domain)`.
pub fn is_home_part(here_log: &Id, here_domain: &str, rules: &LedgerRules, of: &ShownFrom) -> bool {
    match of {
        ShownFrom::Log { log_id, domain_id } => *log_id == *here_log && &**domain_id == here_domain,
        ShownFrom::Source { name } => Config::of(&rules.config)
            .ok()
            .and_then(|c| c.checkable)
            .is_some_and(|Checkable { home }| home.log_id == *here_log && &*home.domain_id == here_domain && home.source.as_deref() == Some(&**name)),
        ShownFrom::None {} => false,
    }
}
record! {
    /// All that decides what a transaction does on a ledger, but for the transaction and the state.
    LedgerRules {
        log_id: Id = "logId",
        /// As the ledger's binding has it.
        config: Rc<[u8]> = "config",
        /// The content hash of its program.
        module: Id = "module",
        domain_id: DomainId = "domainId",
    }
}
/// What a vault knows a ledger's rules by.
pub fn rules_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/rules/v1", encoded)
}

record! {
    /// A transaction and all it brings, apart from when and in which fact it came. Whoever signs is named by id, and their keys are the log's business.
    Transaction {
        intent: TransitionIntent = "intent",
        statements: Vec<SignedStatement> = "statements",
    }
}
pub fn transaction_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/transaction/v1", encoded)
}

record! {
    /// One accepted transaction of a ledger's history, with the entry that brought it.
    StepInput {
        /// The time that counted for it.
        at_ms: u64 = "atMs",
        entry: ShownEntry = "entry",
        /// What Chronolog showed this fact of other logs (`docs/SHOWN.md`).
        shown: Vec<ShownPart> = "shown",
        transaction: Rc<[u8]> = "transaction",
    }
}
pub fn step_input_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/step-input/v1", encoded)
}

/// A step as a claim commits to it: the hash of its input, the root after it, its time, and in a
/// private ledger the hash of its edit's keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepLeaf {
    pub input: Id,
    pub after: Id,
    pub clock_ms: u64,
    pub keys: Option<Id>,
}
const NOTHING: Id = [0; 32];
fn leaf_hash(l: &StepLeaf) -> Id {
    prefixed("chronolog-ledger/step/v1", &[&l.input[..], &l.after[..], &encode(&l.clock_ms)[..], &encode(&l.keys)[..]].concat())
}
fn node_hash(a: &Id, b: &Id) -> Id {
    prefixed("chronolog-ledger/steps/v1", &[*a, *b].concat())
}
/// The root over the steps of a claim; zeros for none. Empty leaves fill the tree up to a power of two.
pub fn steps_root(leaves: &[StepLeaf]) -> Id {
    let mut row: Vec<Id> = leaves.iter().map(leaf_hash).collect();
    let mut empty = NOTHING;
    while row.len() > 1 {
        row = row.chunks(2).map(|two| node_hash(&two[0], two.get(1).unwrap_or(&empty))).collect();
        empty = node_hash(&empty, &empty);
    }
    row.first().copied().unwrap_or(NOTHING)
}
/// Whether `leaf` is step `index` of the `count` under `root`.
pub fn is_step(root: &Id, count: u64, index: u64, leaf: &StepLeaf, path: &[Id]) -> bool {
    let wide = |levels: usize| 1u64 << levels;
    if index >= count || path.len() > 63 || wide(path.len()) < count || !path.is_empty() && wide(path.len() - 1) >= count {
        return false;
    }
    let up = |at: Id, (h, sibling): (usize, &Id)| if index >> h & 1 == 1 { node_hash(sibling, &at) } else { node_hash(&at, sibling) };
    path.iter().enumerate().fold(leaf_hash(leaf), up) == *root
}

record! {
    /// That `count` steps, committed to by `steps`, lead by `rules` from the state `from` to the state `to`,
    /// which a committee signed as the one at `through_ms`. `from_ms` and `to_ms` are the times of the last step
    /// by either, which is what the times of later steps go by: a committee can sign a state long after
    /// its last step, and that must not shut out what people do meanwhile.
    Claim {
        to: Id = "to",
        from: Id = "from",
        to_ms: u64 = "toMs",
        count: u64 = "count",
        rules: Id = "rules",
        steps: Id = "steps",
        from_ms: u64 = "fromMs",
        through_ms: u64 = "throughMs",
    }
}
/// The type of the statements that say a finding: the payload is one, and they have no signers. It stands on
/// evidence the transaction carries, which the kernel checks, and not on anyone's word.
/// SHA-256 of `chronolog-ledger/finding/v1`.
pub const FINDING: Id = [
    0x72, 0xf4, 0xc7, 0x93, 0x95, 0x8a, 0xa3, 0xbe, 0x32, 0x55, 0xe6, 0xaf, 0x64, 0x94, 0xdc, 0xaf,
    0x9e, 0x63, 0x0f, 0x9c, 0xdf, 0x0f, 0xce, 0x96, 0x60, 0x35, 0xa5, 0xb1, 0x0b, 0xf0, 0xb1, 0x24,
];
choice! {
    /// What a ledger found itself (Spec 07 §3).
    Finding {
        /// The transaction carries the one with this hash.
        Carried = "carried" { input: Id = "input" },
        /// It carries every step of the claim.
        Data = "data" { claim: Claim = "claim" },
        /// By the rules, the state refuses that transaction at that time.
        Refused = "refused" { root: Id = "root", input: Id = "input", rules: Id = "rules", clock_ms: u64 = "clockMs" },
        /// A step follows the rules, from where the step before it ended to where the claim says it does.
        Step = "step" { claim: Claim = "claim", index: u64 = "index" },
    }
}
record! { ShownStep { after: Id = "after", input: Rc<[u8]> = "input", clock_ms: u64 = "clockMs", keys: Option<Id> = "keysHash", } }
record! { Before { path: Vec<Id> = "path", after: Id = "after", input: Id = "input", clock_ms: u64 = "clockMs", keys: Option<Id> = "keysHash", } }
record! {
    /// A topic by its name, and the root it has there; none if nothing is in it.
    TopicRoot { name: Rc<str> = "name", root: Option<Id> = "root", }
}
record! {
    /// Where the topics of a step stand in the state before it: their roots in the order of their names, and `witness` for them in the tree of all topics.
    /// `keys` are those of the edit that puts in the new ones, in a private state.
    Above { keys: Option<Rc<[u8]>> = "keys", topics: Vec<TopicRoot> = "topics", witness: Rc<[u8]> = "witness", }
}
/// What the signer of a step in a private state commits to: the keys of the edit in the tree of all topics, and those of the edits in them.
pub fn step_keys_hash(above: Option<&Id>, topics: Option<&Id>) -> Option<Id> {
    (above.is_some() || topics.is_some()).then(|| prefixed("chronolog/step-keys/v1", &[*above.unwrap_or(&NOTHING), *topics.unwrap_or(&NOTHING)].concat()))
}
choice! {
    /// What convinces the kernel of a finding. A `witness` is what the ledger's own program takes as evidence
    /// for the step (Spec 11 §4), and only that knows its form.
    Evidence {
        Carried = "carried" { transaction: Rc<[u8]> = "transaction" },
        Data = "data" { steps: Vec<ShownStep> = "steps" },
        Refused = "refused" { above: Above = "above", rules: Rc<[u8]> = "rules", witness: Rc<[u8]> = "witness", transaction: Rc<[u8]> = "transaction" },
        /// `before` is the step before, absent for the first. `committed` is what the step's signer committed to of `edit_keys`, which only the ledger's
        /// own program can read.
        Step = "step" {
            path: Vec<Id> = "path", above: Above = "above", after: Id = "after", input: Rc<[u8]> = "input", rules: Rc<[u8]> = "rules",
            before: Option<Before> = "before", clock_ms: u64 = "clockMs", witness: Rc<[u8]> = "witness",
            edit_keys: Option<Rc<[u8]>> = "editKeys", committed: Option<Id> = "committed"
        },
    }
}

/// Whose signatures a transaction holds: on what it is to do and on its statements.
fn signers_in(t: &Transaction) -> impl Iterator<Item = &Id> {
    let own = t.intent.body.signers.iter().zip(&t.intent.signatures).filter_map(|(id, signature)| signature.as_ref().map(|_| id));
    let said = t.statements.iter().flat_map(|s| s.core.signers.iter().zip(&s.signatures).map(|(id, _)| id));
    own.chain(said)
}
/// Whose signatures a transaction and what it shows hold, beside its author's own, each once. A log takes it in only when it has all their keys: then
/// everybody who runs it can tell of each whether it is right, and nobody has to wait for a key that there never was. Nor can a transaction of somebody
/// unknown be brought before another ledger that would have to show why it was refused.
pub fn signers(t: &Transaction, evidence: &[Rc<[u8]>]) -> BTreeSet<Id> {
    let mut all: BTreeSet<Id> = signers_in(t).copied().collect();
    for raw in evidence {
        let bytes = match decode_part(raw) {
            Ok(Evidence::Step { input, .. }) => match decode::<StepInput>(&input) {
                Ok(s) => {
                    all.insert(s.entry.by);
                    s.transaction
                }
                Err(_) => continue,
            },
            Ok(Evidence::Refused { transaction, .. } | Evidence::Carried { transaction }) => transaction,
            _ => continue,
        };
        if let Ok(t) = decode::<Transaction>(&bytes) {
            all.extend(signers_in(&t));
        }
    }
    all
}

/// A row of a thing's state: whose, and under which key.
pub type StateAt = (Id, Rc<[u8]>);
/// The rows of a transaction's own ledger that steps shown with it rest on: whether they are so, only this ledger can tell, and so they have to be
/// among what the transaction can reach. What is no evidence has none, and shows nothing later.
pub fn looked_up(b: &IntentBody, evidence: &[Rc<[u8]>]) -> Vec<StateAt> {
    let mut out = Vec::new();
    for raw in evidence {
        let Ok(Evidence::Step { rules: rules_bytes, input, .. }) = decode_part(raw) else { continue };
        let (Ok(rules), Ok(s)) = (decode::<LedgerRules>(&rules_bytes), decode::<StepInput>(&input)) else { continue };
        for part in s.shown {
            if is_home_part(&b.log_id, &b.domain_id, &rules, &part.of) {
                for row in &part.rows {
                    if let Some(at) = state_row_at(&row.path) {
                        out.push(at);
                    }
                }
            }
        }
    }
    out
}
