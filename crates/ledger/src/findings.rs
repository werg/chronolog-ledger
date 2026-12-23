//! What one ledger can establish itself about another by running its rules (Spec 07): that steps lead from
//! one state to another, or that a state refuses a transaction.
use crate::cbor::{decode, decode_part, encode, head, write_text, Cbor, Malformed, Read, Reader};
use crate::ids::{prefixed, sha256, DomainId, Id, PublicKey};
use crate::imports::{ImportedRow, LedgerImport};
use crate::types::{HeldRef, IntentBody, SignedStatement, TransitionIntent};
use crate::{choice, record};
use alloc::{rc::Rc, vec::Vec};

record! { Home { log_id: Id = "logId", domain_id: DomainId = "domainId", } }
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
    /// A transaction and all it brings, apart from when and in which fact it came.
    Transaction {
        keys: Vec<PublicKey> = "keys",
        intent: TransitionIntent = "intent",
        imports: Vec<LedgerImport> = "imports",
        statements: Vec<SignedStatement> = "statements",
    }
}
pub fn transaction_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/transaction/v1", encoded)
}

record! {
    /// One accepted transaction of a ledger's history, with what its program was told of the fact.
    StepInput {
        at_ms: u64 = "atMs",
        fact_id: Id = "factId",
        /// Chronolog's name of the request, from which come those of its effects.
        request: Id = "request",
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
record! { Refusal { at_ms: u64 = "atMs", root: Id = "root", input: Id = "input", rules: Id = "rules", } }
record! { SignedState { log: Id = "log", root: Id = "root", domain: Id = "domain", committee: Id = "committee", through_ms: u64 = "throughMs", } }
record! { OneStep { claim: Claim = "claim", index: u64 = "index", } }

/// The type of the statements that say a finding: the payload is one, and they have no signers. It stands on
/// evidence the transaction carries, which the kernel checks, and not on anyone's word.
/// SHA-256 of `chronolog-ledger/finding/v1`.
pub const FINDING: Id = [
    0x72, 0xf4, 0xc7, 0x93, 0x95, 0x8a, 0xa3, 0xbe, 0x32, 0x55, 0xe6, 0xaf, 0x64, 0x94, 0xdc, 0xaf,
    0x9e, 0x63, 0x0f, 0x9c, 0xdf, 0x0f, 0xce, 0x96, 0x60, 0x35, 0xa5, 0xb1, 0x0b, 0xf0, 0xb1, 0x24,
];
/// What a ledger found itself (Spec 07 §3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Finding {
    /// The transaction carries the one with this hash.
    Carried(Id),
    /// It carries every step of the claim.
    Data(Claim),
    /// By the rules, the state refuses that transaction at that time.
    Refused(Refusal),
    /// A committee signed that state of a ledger.
    Signed(SignedState),
    /// A step follows the rules, from where the step before it ended to where the claim says it does.
    Step(OneStep),
}
impl Cbor for Finding {
    fn read(r: &mut Reader) -> Read<Self> {
        r.tuple(2)?;
        Ok(match r.text()? {
            "Carried" => Self::Carried(Cbor::read(r)?),
            "Data" => Self::Data(Cbor::read(r)?),
            "Refused" => Self::Refused(Cbor::read(r)?),
            "Signed" => Self::Signed(Cbor::read(r)?),
            "Step" => Self::Step(Cbor::read(r)?),
            _ => return Err(Malformed),
        })
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 4, 2);
        let mut case = |name: &str, x: &dyn Fn(&mut Vec<u8>)| {
            write_text(out, name);
            x(out);
        };
        match self {
            Self::Carried(x) => case("Carried", &|out| x.write(out)),
            Self::Data(x) => case("Data", &|out| x.write(out)),
            Self::Refused(x) => case("Refused", &|out| x.write(out)),
            Self::Signed(x) => case("Signed", &|out| x.write(out)),
            Self::Step(x) => case("Step", &|out| x.write(out)),
        }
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
        /// As an import carries them, with a row that says nothing.
        Signed = "signed" { certified: LedgerImport = "certified" },
        /// `before` is the step before, absent for the first. `committed` is what the step's signer committed to of `edit_keys`, which only the ledger's
        /// own program can read.
        Step = "step" {
            path: Vec<Id> = "path", above: Above = "above", after: Id = "after", input: Rc<[u8]> = "input", rules: Rc<[u8]> = "rules",
            before: Option<Before> = "before", clock_ms: u64 = "clockMs", witness: Rc<[u8]> = "witness",
            edit_keys: Option<Rc<[u8]>> = "editKeys", committed: Option<Id> = "committed"
        },
    }
}

/// The objects of a transaction's own ledger that steps shown with it rest on: whether they are so, only this ledger can tell, and so they have to be
/// among what the transaction can reach. What is no evidence has none, and shows nothing later.
pub fn looked_up(b: &IntentBody, evidence: &[Rc<[u8]>]) -> Vec<HeldRef> {
    let transactions = evidence.iter().filter_map(|raw| {
        let bytes = match decode_part(raw).ok()? {
            Evidence::Step { input, .. } => decode::<StepInput>(&input).ok()?.transaction,
            Evidence::Refused { transaction, .. } => transaction,
            _ => return None,
        };
        decode::<Transaction>(&bytes).ok()
    });
    let imports = transactions.flat_map(|t| t.imports).filter(|x| x.attestation.log_id == b.log_id && x.attestation.domain_id == b.domain_id);
    imports.filter_map(|x| if let ImportedRow::Object { object } = &x.row { Some(object.held()) } else { None }).collect()
}

/// The hash of a domain's name, as findings and predicates have it.
pub fn domain_hash(domain: &str) -> Id {
    sha256(domain.as_bytes())
}
