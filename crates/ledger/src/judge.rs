//! Running a ledger's rules over nothing but part of its tables, as that ledger and any other can, and
//! deciding from that whether a finding holds.
use crate::cbor::{decode, decode_part, encode};
use crate::findings::{
    domain_hash, is_step, rules_hash, step_input_hash, steps_root, transaction_hash, Claim, Evidence, Finding, LedgerRules, OneStep, StepInput,
    StepLeaf, Transaction,
};
use crate::ids::{sha256, Id};
use crate::imports::{ImportedRow, LedgerImport};
use crate::kernel::{transition, Accepted, Authority, Call, Outcome};
use crate::quorum;
use crate::state::{require, Code, Fault, Host, OrRefuse, Rule, State, Stop, Tables, Writes};
use crate::work::count;
use alloc::{boxed::Box, rc::Rc, vec::Vec};

/// How far a step may be dated before the latest one before it: facts can settle late, by the policy of the
/// ledger's log.
pub const STEP_SLACK_MS: u64 = 3_600_000;
/// The most a transaction of a checkable ledger may be, with all it reads of the tables: a home has to be
/// handed that, and to run it (Spec 07 §7).
pub const CHECKABLE_BYTES: usize = 512 * 1024;
/// The most fuel its rules may allow: home runs that within one fact, next to what its own contracts take.
pub const CHECKABLE_FUEL: u64 = 4_000_000;

/// Tables that refuse a transition that reads more than a limit (`bounds:not_checkable`).
pub trait Limited: Tables {
    /// Set the limit, in bytes; there is none before.
    fn limit(&mut self, bytes: usize);
    /// The root after `writes`, which reads parts of the tables too.
    fn after(&self, writes: &Writes) -> Rule<Id>;
}
/// What judging another ledger takes of whoever does it.
pub trait Bench: Host {
    /// The hash of the CRL interpreter this ledger runs.
    fn interpreter(&self) -> Id;
    /// Tables that hold nothing but what a witness brings, which must be well formed. What the witness lacks is
    /// a fault of the state, never a part of this ledger's own that is missing.
    fn witnessed<'a>(&'a self, root: &Id, witness: &[u8]) -> Rule<Box<dyn Limited + 'a>>;
}

/// When a transaction came, and what its effects are named by.
pub struct Fact<'a> {
    pub at_ms: u64,
    pub fact_id: Id,
    pub effect_id: &'a dyn Fn(&str) -> Id,
}
pub enum Step {
    Accepted { root: Id, accepted: Accepted },
    Refused { code: Code, stage: u8, fuel: u64 },
}

/// What a transaction brings, as the ledger it was sent to counts it.
fn bytes_of(t: &Transaction) -> usize {
    let statements: usize = t.statements.iter().map(|s| encode(s).len()).sum();
    let imports: usize = t.imports.iter().map(|x| encode(x).len()).sum();
    encode(&t.intent).len() + t.keys.iter().map(|k| k.len()).sum::<usize>() + statements + imports
}

/// One transaction on a ledger whose rules are `rules`, as that ledger runs it and as any other can: over so
/// many bytes of its tables and no more. No finding stands here, since a transaction that rests on one could
/// not be run elsewhere without its evidence, and of `home` nothing is taken that home could not look up.
pub fn run_by_rules(
    rules: &LedgerRules,
    t: &Transaction,
    fact: &Fact,
    mut tables: Box<dyn Limited + '_>,
    vouches: Option<&dyn Fn(&LedgerImport) -> Rule<bool>>,
    host: &impl Host,
) -> Rule<Step> {
    let bytes = bytes_of(t);
    let refused = |code: &'static str| Ok(Step::Refused { code: code.into(), stage: 1, fuel: count(&t.intent.body, bytes, &[]) });
    let Some(left) = CHECKABLE_BYTES.checked_sub(encode(t).len()) else { return refused("bounds:not_checkable") };
    let of_home = |x: &LedgerImport| x.attestation.log_id == rules.home.log_id && x.attestation.domain_id == rules.home.domain_id;
    if t.imports.iter().any(|x| !matches!(x.row, ImportedRow::Object { .. }) && of_home(x)) {
        return refused("import:not_checkable");
    }
    let signs = |who: &Id| t.intent.body.signers.contains(who) || t.statements.iter().any(|s| s.core.signers.contains(who));
    let roles: Vec<(Id, Rc<[u8]>)> =
        rules.holders.iter().filter(|h| signs(&h.principal)).map(|h| (h.principal, h.role.as_bytes().into())).collect();
    tables.limit(left);
    let state = State { log_id: &rules.log_id, domain_id: &rules.domain_id, tables: &*tables };
    let call = Call {
        at_ms: fact.at_ms,
        fact_id: fact.fact_id,
        authority: Authority {
            cut_ms: rules.cut_ms,
            keys: &t.keys,
            revoked: &rules.revoked,
            roles: &roles,
            programs: rules.programs,
            sources: &rules.sources,
            max_fuel: rules.max_fuel,
        },
        effect_id: fact.effect_id,
        statements: &t.statements,
        imports: &t.imports,
        findings: None,
        bytes,
        vouches,
    };
    match transition(&state, &t.intent, &call, host).map_err(Stop::Fault)? {
        Outcome::Refused { code, stage, fuel } => Ok(Step::Refused { code, stage, fuel }),
        Outcome::Accepted(accepted) => match tables.after(&accepted.writes) {
            Ok(root) => Ok(Step::Accepted { root, accepted }),
            Err(Stop::Refused(code)) => Ok(Step::Refused { code, stage: 1, fuel: count(&t.intent.body, bytes, &[]) }),
            Err(fault) => Err(fault),
        },
    }
}

/// Whether what another ledger shows of this one is so. Of an object that has been used up the marker still
/// tells what it said; whatever this ledger cannot tell is not so.
fn is_so(here: &State, x: &LedgerImport) -> Rule<bool> {
    let a = &x.attestation;
    if a.log_id != *here.log_id || &*a.domain_id != here.domain_id {
        return Ok(true);
    }
    let ImportedRow::Object { object } = &x.row else { return Ok(false) };
    if let Some(now) = here.object(&object.object_id)?.filter(|o| o.version == object.version) {
        return Ok(now == *object);
    }
    Ok(here.consumed(&object.reference())?.is_some_and(|used| used.object == sha256(&encode(object))))
}

/// The latest time any step had, after one more.
pub fn clock_after(clock_ms: u64, s: &StepInput) -> u64 {
    clock_ms.max(s.at_ms)
}
/// Whether a step may come after others the latest of which was at `clock_ms`, in a claim.
pub fn is_timely(clock_ms: u64, s: &StepInput, claim: &Claim) -> bool {
    s.at_ms as u128 + STEP_SLACK_MS as u128 >= clock_ms as u128 && s.at_ms <= claim.through_ms
}

struct Judge<'a, B> {
    here: &'a State<'a>,
    bench: &'a B,
}
impl<B: Bench> Judge<'_, B> {
    fn rules(&self, encoded: &[u8], hash: &Id) -> Rule<LedgerRules> {
        let rules: LedgerRules = decode(encoded).or_refuse("codec:invalid_cbor")?;
        require(rules_hash(encoded) == *hash, "finding:other_rules")?;
        require(rules.crl == self.bench.interpreter(), "finding:other_interpreter")?;
        Ok(rules)
    }
    /// Another ledger's transaction over a witness, with this one's word on what it is said to hold.
    fn run(&self, rules: &LedgerRules, root: &Id, witness: &[u8], transaction: &[u8], fact: &Fact) -> Rule<Step> {
        // The nodes of a step's bound take little more than that as evidence; whoever sends more wants to keep others busy
        require(witness.len() <= CHECKABLE_BYTES / 4 * 5, "finding:too_large")?;
        let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
        // First, so that a witness that is none never stands beside a refusal
        let tables = self.bench.witnessed(root, witness)?;
        run_by_rules(rules, &t, fact, tables, Some(&|x| is_so(self.here, x)), self.bench)
    }
    fn step(&self, OneStep { claim, index }: &OneStep, evidence: &Evidence) -> Rule<bool> {
        let Evidence::Step { path, after, input, rules, before, clock_ms, witness } = evidence else { return Ok(false) };
        let leaf = StepLeaf { input: step_input_hash(input), after: *after, clock_ms: *clock_ms };
        if !is_step(&claim.steps, claim.count, *index, &leaf, path) {
            return Ok(false);
        }
        let (from, from_ms) = match (index.checked_sub(1), before) {
            (None, None) => (claim.from, claim.from_ms),
            (Some(i), Some(b)) => {
                let leaf = StepLeaf { input: b.input, after: b.after, clock_ms: b.clock_ms };
                if !is_step(&claim.steps, claim.count, i, &leaf, &b.path) {
                    return Ok(false);
                }
                (b.after, b.clock_ms)
            }
            _ => return Ok(false),
        };
        let s: StepInput = decode(input).or_refuse("codec:invalid_cbor")?;
        let last = index + 1 == claim.count;
        if !is_timely(from_ms, &s, claim) || *clock_ms != clock_after(from_ms, &s) || last && (*after != claim.to || *clock_ms != claim.to_ms) {
            return Ok(false);
        }
        let rules = self.rules(rules, &claim.rules)?;
        let fact = Fact { at_ms: s.at_ms, fact_id: s.fact_id, effect_id: &|slot| s.effect_id(&rules.log_id, slot) };
        let step = self.run(&rules, &from, witness, &s.transaction, &fact)?;
        Ok(matches!(step, Step::Accepted { root, .. } if root == *after))
    }
    fn holds(&self, finding: &Finding, evidence: &Evidence) -> Rule<bool> {
        Ok(match (finding, evidence) {
            (Finding::Carried(input), Evidence::Carried { transaction }) => {
                // An answer about it brings it once more, with the rules: one so large that this no longer fits could be held against every post
                if transaction.len() > CHECKABLE_BYTES {
                    return Ok(false);
                }
                let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
                let bounds = &t.intent.body.bounds;
                transaction_hash(transaction) == *input && bounds.valid_from_ms.is_none() && bounds.valid_until_ms.is_none()
            }
            (Finding::Data(claim), Evidence::Data { steps }) => {
                let leaves: Vec<StepLeaf> =
                    steps.iter().map(|s| StepLeaf { input: step_input_hash(&s.input), after: s.after, clock_ms: s.clock_ms }).collect();
                leaves.len() as u64 == claim.count && steps_root(&leaves) == claim.steps
            }
            (Finding::Signed(f), Evidence::Signed { certified }) => {
                let a = &certified.attestation;
                a.log_id == f.log
                    && domain_hash(&a.domain_id) == f.domain
                    && a.committee == f.committee
                    && a.state_root == f.root
                    && a.through_ms == f.through_ms
                    && quorum::verify(a, &certified.certificate, &certified.committee, self.bench).is_ok()
            }
            (Finding::Step(step), Evidence::Step { .. }) => return self.step(step, evidence),
            (Finding::Refused(f), Evidence::Refused { rules, witness, transaction }) => {
                if transaction_hash(transaction) != f.input {
                    return Ok(false);
                }
                // Only the kernel's own refusal counts: malformed evidence shows nothing. Effects are named only by what is accepted
                let rules = self.rules(rules, &f.rules)?;
                let fact = Fact { at_ms: f.at_ms, fact_id: f.input, effect_id: &|_| f.input };
                matches!(self.run(&rules, &f.root, witness, transaction, &fact)?, Step::Refused { .. })
            }
            _ => false,
        })
    }
}
/// Whether a finding holds by its evidence (`Findings::holds`). Whatever is missing or malformed in what
/// someone else sent means no, on every replica alike. That this ledger's own tables are not at hand is a
/// fault, and decides nothing.
pub fn finding_holds(finding: &[u8], evidence: &[u8], here: &State, bench: &impl Bench) -> Rule<bool> {
    let (Ok(finding), Ok(evidence)) = (decode(finding), decode_part(evidence)) else { return Ok(false) };
    match (Judge { here, bench }).holds(&finding, &evidence) {
        Err(Stop::Refused(_) | Stop::Fault(Fault::State(_))) => Ok(false),
        decided => decided,
    }
}
