//! Deciding whether a finding holds: what another ledger's own program says of its steps, and what this ledger says of itself.
use crate::cbor::{decode, decode_part, encode};
use crate::findings::{
    domain_hash, is_step, rules_hash, step_input_hash, steps_root, transaction_hash, Claim, Evidence, Finding, LedgerRules, OneStep, StepInput,
    StepLeaf, Transaction,
};
use crate::ids::{sha256, Id};
use crate::imports::{ImportedRow, LedgerImport};
use crate::messages::{judge_message, Shown};
use crate::state::{require, Fault, Host, OrRefuse, Rule, State, Stop, Verdict};
use crate::{quorum, size};
use alloc::vec::Vec;

/// The code of what is not refused.
pub const ACCEPTED: &str = "accepted";
/// The most fuel a ledger may allow whose steps can be shown, and what each step shown costs at home: that cannot count a transaction whose form
/// it does not know.
pub const CHECKABLE_FUEL: u64 = 4_000_000;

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

/// Whether a step may come after one at `clock_ms`, in a claim: time never goes back, or what had run out there could be used again.
pub fn is_timely(clock_ms: u64, s: &StepInput, claim: &Claim) -> bool {
    clock_ms <= s.at_ms && s.at_ms <= claim.through_ms
}

struct Judge<'a, H> {
    here: &'a State<'a>,
    host: &'a H,
}
/// When a transaction came, and what Chronolog calls it.
pub struct Fact {
    /// The time that counts for it.
    pub at_ms: u64,
    pub id: Id,
    pub request: Id,
}
impl<H: Host> Judge<'_, H> {
    /// What another ledger's own program says of a transaction over a witness.
    fn run(&self, rules: &[u8], hash: &Id, root: &Id, transaction: &[u8], fact: &Fact, shown: &Shown) -> Rule<Verdict> {
        // The witness of a step is never larger than the step counts. Whoever sends more wants to keep others busy
        require(shown.witness.len() <= size::BOUND && transaction.len() <= size::BOUND, "finding:too_large")?;
        require(rules_hash(rules) == *hash, "finding:other_rules")?;
        let rules: LedgerRules = decode(rules).or_refuse("codec:invalid_cbor")?;
        // What it is said to hold of this ledger only this one can tell. So its transactions have to be written as here
        let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
        for x in &t.imports {
            require(is_so(self.here, x)?, "import:not_so")?;
        }
        Ok(self.host.judge(&rules.module, &judge_message(&rules, root, transaction, fact, shown))?.unwrap_or(Verdict::None))
    }
    fn step(&self, OneStep { claim, index }: &OneStep, evidence: &Evidence) -> Rule<bool> {
        let Evidence::Step { path, after, input, rules, before, clock_ms, witness, edit_keys, keys } = evidence else { return Ok(false) };
        let leaf = StepLeaf { input: step_input_hash(input), after: *after, clock_ms: *clock_ms, keys: *keys };
        if !is_step(&claim.steps, claim.count, *index, &leaf, path) {
            return Ok(false);
        }
        let (from, from_ms) = match (index.checked_sub(1), before) {
            (None, None) => (claim.from, claim.from_ms),
            (Some(i), Some(b)) => {
                let leaf = StepLeaf { input: b.input, after: b.after, clock_ms: b.clock_ms, keys: b.keys };
                if !is_step(&claim.steps, claim.count, i, &leaf, &b.path) {
                    return Ok(false);
                }
                (b.after, b.clock_ms)
            }
            _ => return Ok(false),
        };
        let s: StepInput = decode(input).or_refuse("codec:invalid_cbor")?;
        let last = index + 1 == claim.count;
        if !is_timely(from_ms, &s, claim) || *clock_ms != s.at_ms || last && (*after != claim.to || *clock_ms != claim.to_ms) {
            return Ok(false);
        }
        let fact = Fact { at_ms: s.at_ms, id: s.fact_id, request: s.request };
        let shown = Shown { witness, edit_keys: edit_keys.as_deref(), committed: keys.as_ref() };
        let verdict = self.run(rules, &claim.rules, &from, &s.transaction, &fact, &shown)?;
        Ok(matches!(verdict, Verdict::Outcome { code, root, .. } if code == ACCEPTED && root == *after))
    }
    fn holds(&self, finding: &Finding, evidence: &Evidence) -> Rule<bool> {
        Ok(match (finding, evidence) {
            (Finding::Carried(input), Evidence::Carried { transaction }) => {
                // An answer about it brings it once more, with the rules: one so large that this no longer fits could be held against every post
                if transaction.len() > size::BOUND {
                    return Ok(false);
                }
                let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
                let bounds = &t.intent.body.bounds;
                transaction_hash(transaction) == *input && bounds.valid_from_ms.is_none() && bounds.valid_until_ms.is_none()
            }
            (Finding::Data(claim), Evidence::Data { steps }) => {
                let leaves: Vec<StepLeaf> =
                    steps.iter().map(|s| StepLeaf { input: step_input_hash(&s.input), after: s.after, clock_ms: s.clock_ms, keys: s.keys }).collect();
                leaves.len() as u64 == claim.count && steps_root(&leaves) == claim.steps
            }
            (Finding::Signed(f), Evidence::Signed { certified }) => {
                let a = &certified.attestation;
                a.log_id == f.log
                    && domain_hash(&a.domain_id) == f.domain
                    && a.committee == f.committee
                    && a.state_root == f.root
                    && a.through_ms == f.through_ms
                    && quorum::verify(a, &certified.certificate, &certified.committee, self.host).map(|()| true)?
            }
            (Finding::Step(step), Evidence::Step { .. }) => return self.step(step, evidence),
            (Finding::Refused(f), Evidence::Refused { rules, witness, transaction }) => {
                if transaction_hash(transaction) != f.input {
                    return Ok(false);
                }
                // Only its own refusal counts: malformed evidence shows nothing. Effects are named only by what is accepted
                let fact = Fact { at_ms: f.at_ms, id: f.input, request: f.input };
                let shown = Shown { witness, edit_keys: None, committed: None };
                let verdict = self.run(rules, &f.rules, &f.root, transaction, &fact, &shown)?;
                matches!(verdict, Verdict::Outcome { code, .. } if code != ACCEPTED)
            }
            _ => false,
        })
    }
}
/// Whether a finding holds by its evidence (`Findings::holds`). Whatever is missing or malformed in what
/// someone else sent means no, on every replica alike. That this ledger's own tables are not at hand is a
/// fault, and decides nothing.
pub fn finding_holds(finding: &[u8], evidence: &[u8], here: &State, host: &impl Host) -> Rule<bool> {
    let (Ok(finding), Ok(evidence)) = (decode(finding), decode_part(evidence)) else { return Ok(false) };
    match (Judge { here, host }).holds(&finding, &evidence) {
        Err(Stop::Refused(_) | Stop::Fault(Fault::State(_))) => Ok(false),
        decided => decided,
    }
}
