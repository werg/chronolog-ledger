//! Deciding whether a finding holds: what another ledger's own program says of its steps, and what this ledger says of itself.
use crate::cbor::{decode, decode_part, encode};
use crate::findings::{
    is_step, rules_hash, step_input_hash, step_keys_hash, steps_root, transaction_hash, Above, Claim, Evidence, Finding, LedgerRules,
    StepInput, StepLeaf, Transaction,
};
use crate::ids::{Id, PublicKey};
use crate::imports::{ImportedRow, LedgerImport};
use crate::messages::{judge_message, payload, read_verdict, Shown};
use crate::state::{require, Fault, Host, OrRefuse, Rule, Module, State, Stop, Verdict};
use crate::{quorum, size};
use alloc::{rc::Rc, vec::Vec};
use chronolog_tree::{layout, Edit, EditKeys, Error, Keys, Limits, Store, What};

/// The code of what is not refused.
pub const ACCEPTED: &str = "accepted";
/// The code of what brings a row of this ledger that is not so.
const NOT_SO: &str = "import:not_so";
/// The most fuel a ledger may allow whose steps can be shown, and what each step shown costs at home: that cannot count a transaction whose form
/// it does not know.
pub const CHECKABLE_FUEL: u64 = 4_000_000;

/// Whether what another ledger shows of this one is so. Whatever this ledger cannot tell is not so: a thing on whose rows steps elsewhere rest has to
/// leave them as they are for as long as one of these can be shown here.
fn is_so(here: &State, x: &LedgerImport) -> Rule<bool> {
    let a = &x.certified.attestation;
    if a.log_id != *here.log_id || &*a.domain_id != here.domain_id {
        return Ok(true);
    }
    let ImportedRow::State { key, thing, value } = &x.row else { return Ok(false) };
    Ok(here.said(thing, key)?.as_ref() == Some(value))
}

/// Whether a step may come after one at `clock_ms`, in a claim: time never goes back, or what had run out there could be used again.
pub fn is_timely(clock_ms: u64, s: &StepInput, claim: &Claim) -> bool {
    clock_ms <= s.at_ms && s.at_ms <= claim.through_ms
}

/// The tree of all topics, as far as a step shows it.
struct Names<'a> {
    store: Store,
    tree: chronolog_tree::Id,
    above: &'a Above,
}
impl<'a> Names<'a> {
    /// None if the topics do not have these roots in the state.
    fn open(state: &Id, above: &'a Above) -> Rule<Option<Self>> {
        let shown = || {
            let mut store = Store::new();
            // Every part of a witness takes a byte at least
            let most = above.witness.len();
            let tree = store.open_witness(state, &above.witness, Limits { bytes: most, nodes: most })?;
            let mut all = above.topics.windows(2).all(|two| two[0].name < two[1].name);
            for topic in &above.topics {
                all = all && store.root_at(tree, &[layout::text(&topic.name)])? == topic.root;
            }
            Ok(all.then_some(Self { store, tree, above }))
        };
        known(shown())
    }
    /// The state once the topics have these roots instead, for whoever committed to the keys of that. None if the keys do not fit it.
    fn after(mut self, roots: &[Option<Id>], committed: Option<&Id>) -> Rule<Option<Id>> {
        let private = self.store.is_private(self.tree);
        let paths: Vec<_> = self.above.topics.iter().map(|topic| [layout::text(&topic.name)]).collect();
        let changed = self.above.topics.iter().zip(roots).zip(&paths).filter(|((topic, root), _)| topic.root != **root);
        let edits: Vec<Edit> = changed
            .map(|((_, root), path)| Edit { path, what: root.as_ref().map_or(What::Gone, |root| What::Known { root, private }) })
            .collect();
        let given = self.above.keys.as_ref();
        // A private ledger's step that changes something has keys for the topics and for what is above them, and nothing else has any
        if edits.is_empty() {
            return Ok((given.is_none() && committed.is_none()).then(|| self.store.digest(self.tree)));
        }
        if given.is_some() != private || committed.is_some() != private {
            return Ok(None);
        }
        let mut edited = || {
            let keys = given.map(|bytes| EditKeys::read(bytes)).transpose()?;
            let keys = keys.as_ref().map(Keys::Edit);
            if !self.store.covered(self.tree, &edits, keys)? {
                return Ok(None);
            }
            let after = self.store.edit(self.tree, &edits, keys)?;
            Ok(Some(self.store.digest(after)))
        };
        known(edited())
    }
}
/// What is no evidence shows nothing. That there is no memory is no answer.
fn known<T>(x: Result<Option<T>, Error>) -> Rule<Option<T>> {
    match x {
        Err(Error::Memory) => Err(Stop::Fault(Fault::Memory)),
        x => Ok(x.unwrap_or(None)),
    }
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
    /// The key that signed it, if one did.
    pub author: Option<PublicKey>,
}
impl<H: Host> Judge<'_, H> {
    /// What another ledger's own program says of a transaction over a witness of its topics.
    fn run(&self, rules: &[u8], hash: &Id, above: &Above, transaction: &[u8], fact: &Fact, shown: &Shown) -> Rule<Verdict> {
        // The witness of a step is never larger than the step counts. Whoever sends more wants to keep others busy
        require(shown.witness.len().saturating_add(above.witness.len()) <= size::BOUND && transaction.len() <= size::BOUND, "finding:too_large")?;
        require(rules_hash(rules) == *hash, "finding:other_rules")?;
        let rules: LedgerRules = decode(rules).or_refuse("codec:invalid_cbor")?;
        // What it is said to hold of this ledger only this one can tell. So its transactions have to be written as here
        let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
        for x in &t.imports {
            require(is_so(self.here, x)?, NOT_SO)?;
        }
        let said = self.host.ask(&Module::Rules(rules.module), &judge_message(&rules, &above.topics, transaction, fact, shown))?;
        // What is no verdict counts as none
        Ok(said.and_then(|said| read_verdict(&said).ok()).unwrap_or(Verdict::None))
    }
    fn step(&self, claim: &Claim, index: u64, evidence: &Evidence) -> Rule<bool> {
        let Evidence::Step { path, after, input, rules, before, clock_ms, witness, edit_keys, committed, above } = evidence else { return Ok(false) };
        let Ok(over) = above.keys.as_deref().map(EditKeys::read).transpose() else { return Ok(false) };
        let keys = step_keys_hash(over.map(|keys| keys.hash()).as_ref(), committed.as_ref());
        let leaf = StepLeaf { input: step_input_hash(input), after: *after, clock_ms: *clock_ms, keys };
        if !is_step(&claim.steps, claim.count, index, &leaf, path) {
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
        // The entry was its author's, brought just this transaction, and they had agreed to that. Its command went to a topic that the step shows, or
        // the log would have refused it
        let Ok(LedgerRules { log_id, domain_id, .. }) = decode(rules) else { return Ok(false) };
        let Some((id, message)) = s.entry.of(&log_id, &domain_id, &encode(&Rc::<[u8]>::from(payload(&s.transaction)))) else { return Ok(false) };
        if !above.topics.iter().any(|topic| topic.name == s.entry.command.topic) || !self.host.verify(&s.entry.key, &message, &s.entry.seal.signature)? {
            return Ok(false);
        }
        let fact = Fact { at_ms: s.at_ms, id, author: Some(s.entry.key) };
        let shown = Shown { witness, edit_keys: edit_keys.as_deref(), committed: *committed };
        let Some(names) = Names::open(&from, above)? else { return Ok(false) };
        match self.run(rules, &claim.rules, above, &s.transaction, &fact, &shown)? {
            Verdict::Outcome { code, roots, .. } if code == ACCEPTED && roots.len() == above.topics.len() => {
                Ok(names.after(&roots, committed.as_ref())? == Some(*after))
            }
            _ => Ok(false),
        }
    }
    fn holds(&self, finding: &Finding, evidence: &Evidence) -> Rule<bool> {
        Ok(match (finding, evidence) {
            (Finding::Carried { input }, Evidence::Carried { transaction }) => {
                // An answer about it brings it once more, with the rules: one so large that this no longer fits could be held against every post
                if transaction.len() > size::BOUND {
                    return Ok(false);
                }
                let t: Transaction = decode(transaction).or_refuse("codec:invalid_cbor")?;
                let b = &t.intent.body;
                transaction_hash(transaction) == *input && b.valid_from_ms.is_none() && b.valid_until_ms.is_none()
            }
            (Finding::Data { claim }, Evidence::Data { steps }) => {
                let leaves: Vec<StepLeaf> =
                    steps.iter().map(|s| StepLeaf { input: step_input_hash(&s.input), after: s.after, clock_ms: s.clock_ms, keys: s.keys }).collect();
                leaves.len() as u64 == claim.count && steps_root(&leaves) == claim.steps
            }
            (Finding::Signed { root, log_id, domain_id, committee, through_ms }, Evidence::Signed { certified }) => {
                let a = &certified.attestation;
                (&a.log_id, &a.domain_id, &a.committee, &a.state_root, &a.through_ms) == (log_id, domain_id, committee, root, through_ms)
                    && quorum::verify(certified, self.host).map(|()| true)?
            }
            (Finding::Step { claim, index }, Evidence::Step { .. }) => return self.step(claim, *index, evidence),
            (Finding::Refused { root, input, rules: by, clock_ms }, Evidence::Refused { above, rules, witness, transaction }) => {
                if transaction_hash(transaction) != *input || Names::open(root, above)?.is_none() {
                    return Ok(false);
                }
                // Nobody signed an entry for it, and effects are named only by what is accepted
                let fact = Fact { at_ms: *clock_ms, id: *input, author: None };
                let shown = Shown { witness, edit_keys: None, committed: None };
                // Whatever may be asked for and no honest ledger can take has to be shown as refused, or every post would fall for it (Spec 07 §7.1).
                // So a refusal counts whatever its reason, and so does what this ledger knows not to be so. Malformed evidence shows nothing
                match self.run(rules, by, above, transaction, &fact, &shown) {
                    Err(Stop::Refused(code)) if code == NOT_SO => true,
                    verdict => matches!(verdict?, Verdict::Outcome { code, .. } if code != ACCEPTED),
                }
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
