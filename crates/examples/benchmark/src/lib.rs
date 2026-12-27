//! Curator-operated ZK-verified auto-research and private-task benchmark market (Spec 25).
//!
//! An application-layer example contract built on top of Chronolog's sealed private domains,
//! salted `wasi-proc-v3` RISC Zero process proofs, and Chronolog Ledger's value-conserving kernel.
//! Supports:
//! - Paid anti-overfitting query budgets (`queryFee` + monotonic `maxQueries` per principal)
//! - Mode A (public candidate artifact evaluated on private holdout tasks -> instant milestone payout)
//! - Mode B (private research IP -> atomic SHA-256 hash-locked key reveal for bounty swap, with timeout forfeit)
//! - Unconditional sponsor reclaim after `deadlineMs`.
mod scoring;

use contract::account::says;
use contract::{choice, decode, record, sha256, statement_type, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use scoring::{consume_query_budget, milestone_payout, qualifies_for_bounty, MAX_SCORE_PPM};
use std::rc::Rc;

const NOT_AUTHORIZED: No = No(3);
const ALREADY_EXISTS: No = No(4);
const NOT_FOUND: No = No(5);
const EXPIRED: No = No(6);
const NOT_EXPIRED: No = No(7);
const BUDGET_EXHAUSTED: No = No(8);
const LOCKED: No = No(9);
const INVALID_KEY: No = No(10);
const BAD_PROOF: No = No(11);
const NOTHING_TO_RECLAIM: No = No(12);

const MAX_REVEAL_KEY_BYTES: usize = 256;
const ZK_SCORE_STATEMENT_TYPE: &str = "chronolog-ledger/benchmark/zk-score/v1";

fn bench_key(bench_id: &Id) -> Vec<u8> {
    [&b"bench/"[..], &bench_id[..]].concat()
}
fn query_key(bench_id: &Id, principal: &Id) -> Vec<u8> {
    [&b"q/"[..], &bench_id[..16], &principal[..16]].concat()
}
fn sub_key(sub_id: &Id) -> Vec<u8> {
    [&b"sub/"[..], &sub_id[..]].concat()
}

record! {
    /// Hub configuration stored at `b"hub"`.
    HubConfig {
        asset: Id = "asset",
        proof_verifier: Id = "proofVerifier",
        reveal_window_ms: u64 = "revealWindowMs",
    }
}

record! {
    /// Per-benchmark state stored at `b"bench/" || bench_id`.
    Benchmark {
        max_fuel: u64 = "maxFuel",
        sponsor: Id = "sponsor",
        query_fee: Amount = "queryFee",
        suite_root: Id = "suiteRoot",
        target_ppm: u64 = "targetPpm",
        best_winner: Option<Id> = "bestWinner",
        deadline_ms: u64 = "deadlineMs",
        max_queries: u32 = "maxQueries",
        revealed_key: Option<Rc<[u8]>> = "revealedKey",
        best_score_ppm: u64 = "bestScorePpm",
        evaluator_ref: Id = "evaluatorRef",
        locked_bounty: Amount = "lockedBounty",
        threshold_ppm: u64 = "thresholdPpm",
        pending_winner: Option<Id> = "pendingWinner",
        bounty_remaining: Amount = "bountyRemaining",
        pending_score_ppm: u64 = "pendingScorePpm",
        min_improvement_ppm: u64 = "minImprovementPpm",
        pending_key_commitment: Option<Id> = "pendingKeyCommitment",
        pending_reveal_deadline_ms: u64 = "pendingRevealDeadlineMs",
    }
}

record! {
    /// Per-(benchmark, principal) query counter stored at `b"q/" || bench_id[..16] || principal[..16]`.
    QueryCount {
        used: u32 = "used",
    }
}

record! {
    /// Evaluation submission record stored at `b"sub/" || sub_id`.
    Submission {
        author: Id = "author",
        scored: bool = "scored",
        bench_id: Id = "benchId",
        candidate_ref: Id = "candidateRef",
        key_commitment: Option<Id> = "keyCommitment",
    }
}

record! {
    /// Verified ZK score statement payload signed by `HubConfig.proof_verifier`.
    ZkScoreStatement {
        sub_id: Id = "subId",
        bench_id: Id = "benchId",
        fuel_used: u64 = "fuelUsed",
        score_ppm: u64 = "scorePpm",
        suite_root: Id = "suiteRoot",
        candidate_ref: Id = "candidateRef",
        evaluator_ref: Id = "evaluatorRef",
        /// Hash of the key that opened the candidate for the evaluator, or None where that was open to all. So the key that is revealed for the prize is the one
        /// that the score was reached with.
        key_commitment: Option<Id> = "keyCommitment",
    }
}

choice! { Wish {
    Begin = "begin" {
        asset: Id = "asset",
        proof_verifier: Id = "proofVerifier",
        reveal_window_ms: u64 = "revealWindowMs"
    },
    CreateBenchmark = "createBenchmark" {
        bounty: Amount = "bounty",
        bench_id: Id = "benchId",
        max_fuel: u64 = "maxFuel",
        sponsor: Id = "sponsor",
        query_fee: Amount = "queryFee",
        suite_root: Id = "suiteRoot",
        target_ppm: u64 = "targetPpm",
        deadline_ms: u64 = "deadlineMs",
        max_queries: u32 = "maxQueries",
        evaluator_ref: Id = "evaluatorRef",
        threshold_ppm: u64 = "thresholdPpm",
        min_improvement_ppm: u64 = "minImprovementPpm"
    },
    SubmitEval = "submitEval" {
        sub_id: Id = "subId",
        author: Id = "author",
        bench_id: Id = "benchId",
        candidate_ref: Id = "candidateRef",
        key_commitment: Option<Id> = "keyCommitment"
    },
    RecordZkScore = "recordZkScore" {
        sub_id: Id = "subId",
        bench_id: Id = "benchId",
        fuel_used: u64 = "fuelUsed",
        score_ppm: u64 = "scorePpm"
    },
    RevealKey = "revealKey" {
        bench_id: Id = "benchId",
        secret_key: Rc<[u8]> = "secretKey"
    },
    ForfeitUnrevealed = "forfeitUnrevealed" {
        bench_id: Id = "benchId"
    },
    ReclaimExpired = "reclaimExpired" {
        bench_id: Id = "benchId"
    },
} }

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (hub_at, hub) = q.own::<HubConfig>(b"hub")?;
    let mut yes = Yes::default();
    match (wish, hub) {
        (Wish::Begin { asset, proof_verifier, reveal_window_ms }, None) => {
            if reveal_window_ms == 0 {
                return Err(MALFORMED);
            }
            yes.put(hub_at, &HubConfig { asset, proof_verifier, reveal_window_ms });
        }
        (
            Wish::CreateBenchmark {
                bounty,
                bench_id,
                max_fuel,
                sponsor,
                query_fee,
                suite_root,
                target_ppm,
                deadline_ms,
                max_queries,
                evaluator_ref,
                threshold_ppm,
                min_improvement_ppm,
            },
            Some(hub),
        ) => {
            if !says(q, &sponsor) {
                return Err(NOT_AUTHORIZED);
            }
            if !bounty.is_u128()
                || bounty == Amount::ZERO
                || !query_fee.is_u128()
                || max_fuel == 0
                || max_queries == 0
                || threshold_ppm == 0
                || threshold_ppm > target_ppm
                || target_ppm > MAX_SCORE_PPM
                || min_improvement_ppm > MAX_SCORE_PPM
                || deadline_ms <= q.at_ms
            {
                return Err(MALFORMED);
            }
            let (bench_at, existing) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            if existing.is_some() {
                return Err(ALREADY_EXISTS);
            }
            yes.want(hub.asset, bounty.low());
            yes.put(
                bench_at,
                &Benchmark {
                    max_fuel,
                    sponsor,
                    query_fee,
                    suite_root,
                    target_ppm,
                    best_winner: None,
                    deadline_ms,
                    max_queries,
                    revealed_key: None,
                    best_score_ppm: 0,
                    evaluator_ref,
                    locked_bounty: Amount::ZERO,
                    threshold_ppm,
                    pending_winner: None,
                    bounty_remaining: bounty,
                    pending_score_ppm: 0,
                    min_improvement_ppm,
                    pending_key_commitment: None,
                    pending_reveal_deadline_ms: 0,
                },
            );
        }
        (Wish::SubmitEval { sub_id, author, bench_id, candidate_ref, key_commitment }, Some(hub)) => {
            if !says(q, &author) {
                return Err(NOT_AUTHORIZED);
            }
            let (_, bench_opt) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            let b = bench_opt.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms {
                return Err(EXPIRED);
            }
            let (q_at, qc) = q.own::<QueryCount>(&query_key(&bench_id, &author))?;
            let used = qc.map_or(0, |c| c.used);
            let next_used = consume_query_budget(used, b.max_queries).ok_or(BUDGET_EXHAUSTED)?;
            let (sub_at, existing_sub) = q.own::<Submission>(&sub_key(&sub_id))?;
            if existing_sub.is_some() {
                return Err(ALREADY_EXISTS);
            }
            if b.query_fee > Amount::ZERO && author != b.sponsor {
                let paid = q
                    .takes
                    .iter()
                    .filter(|t| {
                        t.to == Goes::One { id: b.sponsor }
                            && t.laid.is_none()
                            && q.rows
                                .get(t.row as usize)
                                .is_some_and(|r| r.resource_id == hub.asset && r.owner != b.sponsor)
                    })
                    .try_fold(Amount::ZERO, |sum, t| sum.plus(t.amount));
                if paid.is_none_or(|p| p < b.query_fee) {
                    return Err(MALFORMED);
                }
            }
            yes.put(q_at, &QueryCount { used: next_used });
            yes.put(
                sub_at,
                &Submission {
                    author,
                    scored: false,
                    bench_id,
                    candidate_ref,
                    key_commitment,
                },
            );
        }
        (Wish::RecordZkScore { sub_id, bench_id, fuel_used, score_ppm }, Some(hub)) => {
            let (bench_at, bench_opt) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            let mut b = bench_opt.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms {
                return Err(EXPIRED);
            }
            let (sub_at, sub_opt) = q.own::<Submission>(&sub_key(&sub_id))?;
            let mut sub = sub_opt.ok_or(NOT_FOUND)?;
            if sub.bench_id != bench_id {
                return Err(MALFORMED);
            }
            if sub.scored {
                return Err(ALREADY_EXISTS);
            }
            // While a prize waits for its winner's key, no other score is taken: it would be used up without a chance at the prize
            if b.pending_winner.is_some() {
                return Err(LOCKED);
            }
            let expected_type = statement_type(ZK_SCORE_STATEMENT_TYPE);
            let verified = q.statements.iter().any(|s| {
                s.core.type_id == expected_type
                    && s.core.signers.contains(&hub.proof_verifier)
                    && decode::<ZkScoreStatement>(&s.core.payload).is_ok_and(|st| {
                        st.sub_id == sub_id
                            && st.bench_id == bench_id
                            && st.suite_root == b.suite_root
                            && st.evaluator_ref == b.evaluator_ref
                            && st.candidate_ref == sub.candidate_ref
                            && st.key_commitment == sub.key_commitment
                            && st.score_ppm == score_ppm
                            && st.fuel_used == fuel_used
                    })
            });
            if !verified {
                return Err(BAD_PROOF);
            }
            sub.scored = true;
            yes.put(sub_at, &sub);

            if qualifies_for_bounty(score_ppm, b.threshold_ppm, b.best_score_ppm, b.min_improvement_ppm, fuel_used, b.max_fuel) {
                let remaining = b.bounty_remaining.low();
                let payout = milestone_payout(remaining, score_ppm, b.threshold_ppm, b.target_ppm);
                match sub.key_commitment {
                    None => {
                        // Mode A: public candidate -> immediate milestone payout
                        b.best_score_ppm = score_ppm;
                        b.best_winner = Some(sub.author);
                        if payout > 0 {
                            b.bounty_remaining = Amount::from_u128(remaining - payout);
                            yes.give(q.mine(&hub.asset)?, payout, Goes::One { id: sub.author });
                        }
                        yes.put(bench_at, &b);
                    }
                    Some(commit) => {
                        // Mode B: private IP -> lock bounty until winner reveals decryption key
                        if payout > 0 {
                            b.bounty_remaining = Amount::from_u128(remaining - payout);
                            b.locked_bounty = Amount::from_u128(payout);
                            b.pending_winner = Some(sub.author);
                            b.pending_key_commitment = Some(commit);
                            b.pending_score_ppm = score_ppm;
                            b.pending_reveal_deadline_ms = q.at_ms.saturating_add(hub.reveal_window_ms);
                            yes.put(bench_at, &b);
                        }
                    }
                }
            }
        }
        (Wish::RevealKey { bench_id, secret_key }, Some(hub)) => {
            let (bench_at, bench_opt) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            let mut b = bench_opt.ok_or(NOT_FOUND)?;
            let (Some(winner), Some(commit)) = (b.pending_winner, b.pending_key_commitment) else {
                return Err(INVALID_KEY);
            };
            let payout = b.locked_bounty.low();
            if payout == 0 {
                return Err(INVALID_KEY);
            }
            if q.at_ms >= b.pending_reveal_deadline_ms {
                return Err(EXPIRED);
            }
            if secret_key.is_empty() || secret_key.len() > MAX_REVEAL_KEY_BYTES {
                return Err(MALFORMED);
            }
            if sha256(&secret_key) != commit {
                return Err(INVALID_KEY);
            }
            b.best_score_ppm = b.pending_score_ppm;
            b.best_winner = Some(winner);
            b.revealed_key = Some(secret_key);
            b.locked_bounty = Amount::ZERO;
            b.pending_winner = None;
            b.pending_key_commitment = None;
            b.pending_score_ppm = 0;
            b.pending_reveal_deadline_ms = 0;
            yes.give(q.mine(&hub.asset)?, payout, Goes::One { id: winner });
            yes.put(bench_at, &b);
        }
        (Wish::ForfeitUnrevealed { bench_id }, Some(_hub)) => {
            let (bench_at, bench_opt) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            let mut b = bench_opt.ok_or(NOT_FOUND)?;
            if b.locked_bounty == Amount::ZERO || b.pending_winner.is_none() {
                return Err(MALFORMED);
            }
            if q.at_ms < b.pending_reveal_deadline_ms {
                return Err(NOT_EXPIRED);
            }
            let restored = b
                .bounty_remaining
                .low()
                .checked_add(b.locked_bounty.low())
                .ok_or(MALFORMED)?;
            b.bounty_remaining = Amount::from_u128(restored);
            b.locked_bounty = Amount::ZERO;
            b.pending_winner = None;
            b.pending_key_commitment = None;
            b.pending_score_ppm = 0;
            b.pending_reveal_deadline_ms = 0;
            yes.put(bench_at, &b);
        }
        (Wish::ReclaimExpired { bench_id }, Some(hub)) => {
            let (bench_at, bench_opt) = q.own::<Benchmark>(&bench_key(&bench_id))?;
            let mut b = bench_opt.ok_or(NOT_FOUND)?;
            if q.at_ms < b.deadline_ms {
                return Err(NOT_EXPIRED);
            }
            if b.locked_bounty != Amount::ZERO || b.pending_winner.is_some() {
                return Err(LOCKED);
            }
            let remaining = b.bounty_remaining.low();
            if remaining == 0 {
                return Err(NOTHING_TO_RECLAIM);
            }
            b.bounty_remaining = Amount::ZERO;
            yes.give(q.mine(&hub.asset)?, remaining, Goes::One { id: b.sponsor });
            yes.put(bench_at, &b);
        }
        _ => return Err(MALFORMED),
    }
    Ok(yes)
}
