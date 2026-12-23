//! What one ledger can establish itself about another by running its rules (Spec 07): that steps lead from
//! one state to another, or that a state refuses a transaction.
use crate::cbor::{encode, head, write_text, Cbor, Malformed, Read, Reader};
use crate::ids::{effect_id, prefixed, sha256, DomainId, Id, PublicKey};
use crate::imports::{ImportSource, LedgerImport};
use crate::kernel::Programs;
use crate::types::{SignedStatement, TransitionIntent};
use crate::{choice, names, record};
use alloc::{rc::Rc, vec::Vec};

names! {
    /// What the kernel accepts and writes, by name: a ledger shows only steps of rules that name its own.
    Kernel { V1 = "chronolog-ledger/kernel/v1", }
}
record! { RoleHolder { role: Rc<str> = "role", principal: Id = "principalId", } }
record! { Home { log_id: Id = "logId", domain_id: DomainId = "domainId", } }
record! {
    /// All that decides what a transaction does on a ledger, but for the transaction and the state.
    LedgerRules {
        /// The hash of the pinned CRL interpreter.
        crl: Id = "crl",
        /// The ledger with the vault. Only objects are imported from it: that is all it can tell of its own past.
        home: Home = "home",
        log_id: Id = "logId",
        kernel: Kernel = "kernel",
        /// Who has which role. The log's own authority is not asked.
        holders: Vec<RoleHolder> = "holders",
        max_fuel: u64 = "maxFuel",
        sources: Vec<ImportSource> = "sources",
        domain_id: DomainId = "domainId",
        programs: Programs = "programs",
        cut_ms: u64 = "authorityCutMs",
        revoked: Vec<Id> = "revokedPrincipals",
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
    /// One accepted transaction of a ledger's history, with what the kernel is told of its fact. Author,
    /// command and partition are the request its effects are named by.
    StepInput {
        at_ms: u64 = "atMs",
        author: Rc<str> = "author",
        fact_id: Id = "factId",
        command_id: Rc<str> = "commandId",
        partition: Rc<str> = "partition",
        transaction: Rc<[u8]> = "transaction",
    }
}
impl StepInput {
    pub fn effect_id(&self, log: &Id, slot: &str) -> Id {
        effect_id(log, &self.partition, &self.author, &self.command_id, slot)
    }
}
pub fn step_input_hash(encoded: &[u8]) -> Id {
    prefixed("chronolog-ledger/step-input/v1", encoded)
}

/// A step as a claim commits to it: the hash of its input, the root after it, and the latest time any step
/// had by then.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepLeaf {
    pub input: Id,
    pub after: Id,
    pub clock_ms: u64,
}
const NOTHING: Id = [0; 32];
fn leaf_hash(l: &StepLeaf) -> Id {
    prefixed("chronolog-ledger/step/v1", &[&l.input[..], &l.after[..], &encode(&l.clock_ms)[..]].concat())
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
    /// which a committee signed as the one at `through_ms`. `from_ms` and `to_ms` are the latest time any step
    /// had by either, which is what the times of later steps go by: a committee can sign a state long after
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

record! { ShownStep { after: Id = "after", input: Rc<[u8]> = "input", clock_ms: u64 = "clockMs", } }
record! { Before { path: Vec<Id> = "path", after: Id = "after", input: Id = "input", clock_ms: u64 = "clockMs", } }
choice! {
    /// What convinces the kernel of a finding. A `witness` holds what of a state running a transaction reads;
    /// only the tables know its form.
    Evidence {
        Carried = "carried" { transaction: Rc<[u8]> = "transaction" },
        Data = "data" { steps: Vec<ShownStep> = "steps" },
        Refused = "refused" { rules: Rc<[u8]> = "rules", witness: Rc<[u8]> = "witness", transaction: Rc<[u8]> = "transaction" },
        /// As an import carries them, with a row that says nothing.
        Signed = "signed" { certified: LedgerImport = "certified" },
        /// `before` is the step before, absent for the first.
        Step = "step" {
            path: Vec<Id> = "path", after: Id = "after", input: Rc<[u8]> = "input", rules: Rc<[u8]> = "rules",
            before: Option<Before> = "before", clock_ms: u64 = "clockMs", witness: Rc<[u8]> = "witness"
        },
    }
}

/// The hash of a domain's name, as findings and predicates have it.
pub fn domain_hash(domain: &str) -> Id {
    sha256(domain.as_bytes())
}
