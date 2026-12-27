//! On-log law-governed program admission by L + 1 checker claims (Spec 17 §5–§6).
//!
//! A law-governed thing binds a `laws` hash beside its `program` hash. Before any entry may ask it,
//! `L + 1` distinct enrolled checkers run the resource's pinned proof checker (such as `antt-image`)
//! off-path, commit to the marks of their run (`Commit`), which have to be the same for all, and reveal signed Chronolog derivation
//! claims (`Admit`) that permanently write `admitted/<hash(laws, module)>`. If a claim is later shown
//! false, `L + 1` enrolled checkers sign a refutation (`Convict`) that permanently stops the module
//! while leaving rows and exits open.
use crate::ask::Ask;
use crate::cbor::decode;
use crate::ids::{admit_commit, admitted_id, statement_type, Id};
use crate::intent::IntentBody;
use crate::signed::MAX_SIGNERS;
use crate::topics::{How, Uses};
use crate::state::{require, OrRefuse, Rule, State, Table, Topic, Writes};
use crate::supply::strictly_sorted;
use crate::types::StatementCore;
use crate::{choice, record};
use alloc::{rc::Rc, vec::Vec};

/// Maximum number of admission actions in one transition.
pub const MAX_ADMISSIONS: usize = 4;
/// Maximum number of enrolled checkers in a ledger's admission policy.
pub const MAX_CHECKERS: usize = 64;
/// Maximum length of a conviction reason string, in bytes.
pub const MAX_REASON_BYTES: usize = 256;
/// Maximum encoded size of a row in `Table::Admitted`.
pub const MAX_ADMISSION_ROW_BYTES: usize = 4096;

/// Statement type for an enrolled checker's positive derivation claim (`AdmitClaim`).
pub fn admit_claim_type() -> Id {
    statement_type("chronolog-ledger/admit-claim/v1")
}
/// Statement type for `L + 1` enrolled checkers' refutation of a false admission (`AdmitRefute`).
pub fn admit_refute_type() -> Id {
    statement_type("chronolog-ledger/admit-refute/v1")
}

/// Key under `Table::Admitted` for a checker's phase-1 anti-copying commitment.
pub fn commit_key(checker: &Id) -> Vec<u8> {
    let mut key = Vec::with_capacity(33);
    key.push(1);
    key.extend_from_slice(checker);
    key
}

record! {
    /// Enrolled proof checkers and liar bound `L` (Spec 17 §6).
    /// Admission and conviction each require `liars + 1` distinct enrolled checkers.
    AdmissionPolicy {
        liars: u32 = "liars",
        checkers: Vec<Id> = "checkers",
    }
}
impl AdmissionPolicy {
    pub fn is_valid(&self) -> bool {
        !self.checkers.is_empty()
            && self.checkers.len() <= MAX_CHECKERS
            && strictly_sorted(&self.checkers)
            && usize::try_from(self.liars).ok().and_then(|l| l.checked_add(1)).is_some_and(|need| need <= self.checkers.len() && need <= MAX_SIGNERS)
    }
    pub fn needed(&self) -> usize {
        (self.liars as usize).saturating_add(1)
    }
    pub fn is_checker(&self, who: &Id) -> bool {
        self.checkers.binary_search(who).is_ok()
    }
}

record! {
    /// One checker's revealed proof-check claim for `AdmissionAct::Admit`.
    CheckerClaim {
        marks: Id = "marks",
        checker: Id = "checker",
        statement: Id = "statement",
    }
}

choice! {
    /// An on-log law-admission action targeting `admitted/<hash(laws, module)>`.
    AdmissionAct {
        /// Phase 1 (anti-copying commit): checker commits `admit_commit(laws, module, proof, checker, marks)`.
        Commit = "commit" {
            laws: Id = "laws",
            module: Id = "module",
            checker: Id = "checker",
            commitment: Id = "commitment"
        },
        /// Phase 2 (reveal & permanent admission): `L + 1` enrolled checkers' signed claims admit `(laws, module)`.
        Admit = "admit" {
            laws: Id = "laws",
            proof: Id = "proof",
            claims: Vec<CheckerClaim> = "claims",
            module: Id = "module"
        },
        /// Fraud challenge: `L + 1` enrolled checkers' signed refutation convicts false claimers and stops `(laws, module)`.
        Convict = "convict" {
            laws: Id = "laws",
            module: Id = "module",
            refuters: Vec<Id> = "refuters",
            statement: Id = "statement"
        },
    }
}
impl AdmissionAct {
    pub fn target(&self) -> Id {
        match self {
            Self::Commit { laws, module, .. } | Self::Admit { laws, module, .. } | Self::Convict { laws, module, .. } => admitted_id(laws, module),
        }
    }
}

record! {
    /// Canonical payload of an `ADMIT_CLAIM` signed statement (one checker per statement).
    AdmitClaimPayload {
        laws: Id = "laws",
        marks: Id = "marks",
        proof: Id = "proof",
        module: Id = "module",
        passed: bool = "passed",
    }
}

record! {
    /// Canonical payload of an `ADMIT_REFUTE` signed statement (`L + 1` checkers co-signing).
    AdmitRefutePayload {
        laws: Id = "laws",
        proof: Id = "proof",
        module: Id = "module",
        reason: Rc<str> = "reason",
    }
}

record! {
    /// Record of a conviction stopping an admitted `(laws, module)` pair.
    Conviction {
        at_ms: u64 = "atMs",
        guilty: Vec<Id> = "guilty",
        reason: Rc<str> = "reason",
        refuters: Vec<Id> = "refuters",
    }
}

record! {
    /// Permanent on-log row at `(Topic::Admitted(admitted_id(laws, module)), Table::Admitted, &[])`.
    AdmittedRecord {
        laws: Id = "laws",
        marks: Vec<Id> = "marks",
        proof: Id = "proof",
        claims: Vec<Id> = "claims",
        module: Id = "module",
        convicted: Option<Conviction> = "convicted",
        admitted_at_ms: u64 = "admittedAtMs",
    }
}

/// Stage 1: shape checks from the intent bytes alone.
pub fn check_shapes(acts: &[AdmissionAct]) -> Rule<()> {
    for (i, act) in acts.iter().enumerate() {
        let target = act.target();
        require(!acts[..i].iter().any(|prev| prev.target() == target), "admit:malformed")?;
        match act {
            AdmissionAct::Commit { .. } => {}
            AdmissionAct::Admit { claims, .. } => {
                require(!claims.is_empty() && claims.len() <= MAX_SIGNERS, "admit:malformed")?;
                let checkers: Vec<Id> = claims.iter().map(|c| c.checker).collect();
                require(strictly_sorted(&checkers), "admit:malformed")?;
            }
            AdmissionAct::Convict { refuters, .. } => {
                require(!refuters.is_empty() && refuters.len() <= MAX_SIGNERS && strictly_sorted(refuters), "admit:malformed")?;
            }
        }
    }
    Ok(())
}

/// What a verified admission action will write in Stage 6.
pub enum Planned {
    Commit { target: Id, checker: Id, commitment: Id },
    Admit { target: Id, record: AdmittedRecord },
    Convict { target: Id, record: AdmittedRecord },
}

fn find_statement<'a>(statements: &'a [(Id, &'a StatementCore)], digest: &Id) -> Option<&'a StatementCore> {
    statements.iter().find(|(id, _)| id == digest).map(|(_, core)| *core)
}

/// Stage 3: validate all admission actions against policy, state, signers, and verified statements.
pub fn check(
    state: &State,
    policy: Option<&AdmissionPolicy>,
    acts: &[AdmissionAct],
    signers: &[Id],
    statements: &[(Id, &StatementCore)],
    now_ms: u64,
) -> Rule<Vec<Planned>> {
    if acts.is_empty() {
        return Ok(Vec::new());
    }
    let policy = policy.or_refuse("admit:disabled")?;
    let claim_type = admit_claim_type();
    let refute_type = admit_refute_type();
    let mut planned = Vec::with_capacity(acts.len());
    for act in acts {
        let target = act.target();
        match act {
            AdmissionAct::Commit { laws: _, module: _, checker, commitment } => {
                require(policy.is_checker(checker), "admit:not_checker")?;
                require(signers.contains(checker), "admit:not_signed")?;
                require(admitted(state, &target)?.is_none(), "admit:already_done")?;
                require(admit_commitment(state, &target, checker)?.is_none(), "admit:already_done")?;
                planned.push(Planned::Commit { target, checker: *checker, commitment: *commitment });
            }
            AdmissionAct::Admit { laws, proof, claims, module } => {
                require(claims.len() >= policy.needed(), "admit:too_few_claims")?;
                for c in claims {
                    require(policy.is_checker(&c.checker), "admit:not_checker")?;
                }
                require(admitted(state, &target)?.is_none(), "admit:already_done")?;
                // Every run of the same check leaves the same marks. So whoever made some up is found out by those who did run it, and lets nothing in with them
                require(claims.windows(2).all(|c| c[0].marks == c[1].marks), "admit:other_marks")?;
                let mut checkers = Vec::with_capacity(claims.len());
                let mut marks = Vec::with_capacity(claims.len());
                for c in claims {
                    let core = find_statement(statements, &c.statement).or_refuse("admit:invalid_claim")?;
                    require(core.type_id == claim_type && core.signers.as_slice() == [c.checker], "admit:invalid_claim")?;
                    let payload: AdmitClaimPayload = decode(&core.payload).or_refuse("admit:invalid_claim")?;
                    require(
                        payload.passed && payload.laws == *laws && payload.module == *module && payload.proof == *proof && payload.marks == c.marks,
                        "admit:invalid_claim",
                    )?;
                    let expected = admit_commit(laws, module, proof, &c.checker, &c.marks);
                    let committed = admit_commitment(state, &target, &c.checker)?.or_refuse("admit:uncommitted")?;
                    require(committed == expected, "admit:invalid_claim")?;
                    checkers.push(c.checker);
                    marks.push(c.marks);
                }
                planned.push(Planned::Admit {
                    target,
                    record: AdmittedRecord { laws: *laws, marks, proof: *proof, claims: checkers, module: *module, convicted: None, admitted_at_ms: now_ms },
                });
            }
            AdmissionAct::Convict { laws, module, refuters, statement } => {
                require(refuters.len() >= policy.needed(), "admit:too_few_claims")?;
                for r in refuters {
                    require(policy.is_checker(r), "admit:not_checker")?;
                }
                let core = find_statement(statements, statement).or_refuse("admit:invalid_claim")?;
                require(core.type_id == refute_type && core.signers == *refuters, "admit:invalid_claim")?;
                let payload: AdmitRefutePayload = decode(&core.payload).or_refuse("admit:invalid_claim")?;
                require(payload.laws == *laws && payload.module == *module && payload.reason.len() <= MAX_REASON_BYTES, "admit:invalid_claim")?;
                let current = admitted(state, &target)?.or_refuse("admit:not_admitted")?;
                require(current.convicted.is_none(), "admit:already_done")?;
                require(current.proof == payload.proof, "admit:invalid_claim")?;
                let record = AdmittedRecord {
                    convicted: Some(Conviction { at_ms: now_ms, guilty: current.claims.clone(), reason: payload.reason, refuters: refuters.clone() }),
                    ..current
                };
                planned.push(Planned::Convict { target, record });
            }
        }
    }
    Ok(planned)
}

/// Stage 6: apply planned admission writes.
pub fn write(writes: &mut Writes, planned: &[Planned]) {
    for item in planned {
        match item {
            Planned::Commit { target, checker, commitment } => {
                writes.put(Topic::Admitted(*target), Table::Admitted, &commit_key(checker), commitment);
            }
            Planned::Admit { target, record } | Planned::Convict { target, record } => {
                writes.put(Topic::Admitted(*target), Table::Admitted, &[], record);
            }
        }
    }
}

/// Admission record for `admitted/<id>`.
pub fn admitted(state: &State, id: &Id) -> Rule<Option<AdmittedRecord>> {
    state.read(Topic::Admitted(*id), Table::Admitted, &[])
}
/// Phase-1 anti-copying commitment of `checker` for `admitted/<id>`.
fn admit_commitment(state: &State, id: &Id, checker: &Id) -> Rule<Option<Id>> {
    state.read(Topic::Admitted(*id), Table::Admitted, &commit_key(checker))
}
/// The topics that say whether what is asked was let in, and those of what is let in here.
pub fn name(b: &IntentBody, brought: &[Id], uses: &mut Uses) {
    for x in &b.asks {
        for laws in x.laws.iter().chain(&x.next_laws) {
            uses.note(Topic::Admitted(admitted_id(laws, &x.own_program())), How::Read);
            brought.iter().for_each(|id| uses.note(Topic::Admitted(admitted_id(laws, id)), How::Read));
        }
    }
    b.admissions.iter().for_each(|act| uses.note(Topic::Admitted(act.target()), How::Write));
}
/// Whether the program that this ask names may answer: it was let in under the thing's laws, or the thing's own was convicted and this is the way out.
pub fn may_answer(state: &State, ask: &Ask) -> Rule<()> {
    match (&ask.laws, &ask.instead) {
        (None, _) => Ok(()),
        (Some(laws), None) => require_admitted(state, laws, &ask.program),
        (Some(laws), Some(own)) => require_convicted(state, laws, &own.program),
    }
}
/// Ensures an admitted record exists and has not been convicted for `(laws, module)`.
pub fn require_admitted(state: &State, laws: &Id, module: &Id) -> Rule<()> {
    let record = admitted(state, &admitted_id(laws, module))?.or_refuse("program:not_admitted")?;
    require(record.convicted.is_none(), "program:convicted")
}

/// That this program was let in under these laws once and is convicted, so the way out may answer in its place.
pub fn require_convicted(state: &State, laws: &Id, module: &Id) -> Rule<()> {
    let record = admitted(state, &admitted_id(laws, module))?.or_refuse("program:not_admitted")?;
    require(record.convicted.is_some(), "program:not_convicted")
}
