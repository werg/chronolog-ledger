//! Curator-operated ZK-verified auto-research and private-task benchmark market (Spec 25).
mod scoring;

use contract::account::says;
use contract::{choice, decode, record, sha256, statement_type, yes, Amount, Goes, Id, Look, Mine, Needs, No, Question, Said, SaidExt, State, MALFORMED};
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

fn bench_key(bench_id: &Id) -> Vec<u8> { [&b"bench/"[..], &bench_id[..]].concat() }
fn query_key(bench_id: &Id, principal: &Id) -> Vec<u8> { [&b"q/"[..], &bench_id[..16], &principal[..16]].concat() }
fn sub_key(sub_id: &Id) -> Vec<u8> { [&b"sub/"[..], &sub_id[..]].concat() }

record! { HubConfig { asset: Id = "asset", proof_verifier: Id = "proofVerifier", reveal_window_ms: u64 = "revealWindowMs", } }
record! {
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
record! { QueryCount { used: u32 = "used", } }
record! { Submission { author: Id = "author", scored: bool = "scored", bench_id: Id = "benchId", candidate_ref: Id = "candidateRef", key_commitment: Option<Id> = "keyCommitment", } }
record! {
    ZkScoreStatement {
        sub_id: Id = "subId",
        bench_id: Id = "benchId",
        fuel_used: u64 = "fuelUsed",
        score_ppm: u64 = "scorePpm",
        suite_root: Id = "suiteRoot",
        candidate_ref: Id = "candidateRef",
        evaluator_ref: Id = "evaluatorRef",
        key_commitment: Option<Id> = "keyCommitment",
    }
}

choice! { Wish {
    Begin = "begin" { asset: Id = "asset", proof_verifier: Id = "proofVerifier", reveal_window_ms: u64 = "revealWindowMs" },
    CreateBenchmark = "createBenchmark" {
        bounty: Amount = "bounty", bench_id: Id = "benchId", max_fuel: u64 = "maxFuel", sponsor: Id = "sponsor",
        query_fee: Amount = "queryFee", suite_root: Id = "suiteRoot", target_ppm: u64 = "targetPpm", deadline_ms: u64 = "deadlineMs",
        max_queries: u32 = "maxQueries", evaluator_ref: Id = "evaluatorRef", threshold_ppm: u64 = "thresholdPpm", min_improvement_ppm: u64 = "minImprovementPpm"
    },
    SubmitEval = "submitEval" { sub_id: Id = "subId", author: Id = "author", bench_id: Id = "benchId", candidate_ref: Id = "candidateRef", key_commitment: Option<Id> = "keyCommitment" },
    RecordZkScore = "recordZkScore" { sub_id: Id = "subId", bench_id: Id = "benchId", fuel_used: u64 = "fuelUsed", score_ppm: u64 = "scorePpm" },
    RevealKey = "revealKey" { bench_id: Id = "benchId", secret_key: Rc<[u8]> = "secretKey" },
    ForfeitUnrevealed = "forfeitUnrevealed" { bench_id: Id = "benchId" },
    ReclaimExpired = "reclaimExpired" { bench_id: Id = "benchId" },
} }

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(1_000, input)
}
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Said, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let hub = state.get::<HubConfig>(b"hub")?;
    let mut said = yes();
    match (wish, hub) {
        (Wish::Begin { asset, proof_verifier, reveal_window_ms }, None) => {
            if reveal_window_ms == 0 { return Err(MALFORMED); }
            state.set(b"hub", &HubConfig { asset, proof_verifier, reveal_window_ms })?;
        }
        (
            Wish::CreateBenchmark { bounty, bench_id, max_fuel, sponsor, query_fee, suite_root, target_ppm, deadline_ms, max_queries, evaluator_ref, threshold_ppm, min_improvement_ppm },
            Some(hub),
        ) => {
            if !says(q, mine, &sponsor) { return Err(NOT_AUTHORIZED); }
            if !bounty.is_u128() || bounty == Amount::ZERO || !query_fee.is_u128() || max_fuel == 0 || max_queries == 0
                || threshold_ppm == 0 || threshold_ppm > target_ppm || target_ppm > MAX_SCORE_PPM || min_improvement_ppm > MAX_SCORE_PPM || deadline_ms <= q.at_ms
            {
                return Err(MALFORMED);
            }
            let bk = bench_key(&bench_id);
            if state.has(&bk) { return Err(ALREADY_EXISTS); }
            said.want(hub.asset, bounty.low());
            state.set(&bk, &Benchmark {
                max_fuel, sponsor, query_fee, suite_root, target_ppm, best_winner: None, deadline_ms, max_queries,
                revealed_key: None, best_score_ppm: 0, evaluator_ref, locked_bounty: Amount::ZERO, threshold_ppm,
                pending_winner: None, bounty_remaining: bounty, pending_score_ppm: 0, min_improvement_ppm,
                pending_key_commitment: None, pending_reveal_deadline_ms: 0,
            })?;
        }
        (Wish::SubmitEval { sub_id, author, bench_id, candidate_ref, key_commitment }, Some(hub)) => {
            if !says(q, mine, &author) { return Err(NOT_AUTHORIZED); }
            let b = state.get::<Benchmark>(&bench_key(&bench_id))?.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms { return Err(EXPIRED); }
            let qk = query_key(&bench_id, &author);
            let used = state.get::<QueryCount>(&qk)?.map_or(0, |c| c.used);
            let next_used = consume_query_budget(used, b.max_queries).ok_or(BUDGET_EXHAUSTED)?;
            let sk = sub_key(&sub_id);
            if state.has(&sk) { return Err(ALREADY_EXISTS); }
            if b.query_fee > Amount::ZERO && author != b.sponsor {
                let paid = q.takes.iter().filter(|t| {
                    t.to == Goes::One { id: b.sponsor } && t.laid.is_none()
                        && q.rows.get(t.row as usize).is_some_and(|r| r.resource_id == hub.asset && r.owner != b.sponsor)
                }).try_fold(Amount::ZERO, |sum, t| sum.plus(t.amount));
                if paid.is_none_or(|p| p < b.query_fee) { return Err(MALFORMED); }
            }
            state.set(&qk, &QueryCount { used: next_used })?;
            state.set(&sk, &Submission { author, scored: false, bench_id, candidate_ref, key_commitment })?;
        }
        (Wish::RecordZkScore { sub_id, bench_id, fuel_used, score_ppm }, Some(hub)) => {
            let bk = bench_key(&bench_id);
            let mut b = state.get::<Benchmark>(&bk)?.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms { return Err(EXPIRED); }
            let sk = sub_key(&sub_id);
            let mut sub = state.get::<Submission>(&sk)?.ok_or(NOT_FOUND)?;
            if sub.bench_id != bench_id { return Err(MALFORMED); }
            if sub.scored { return Err(ALREADY_EXISTS); }
            if b.pending_winner.is_some() { return Err(LOCKED); }
            let expected_type = statement_type(ZK_SCORE_STATEMENT_TYPE);
            let verified = q.statements.iter().any(|s| {
                s.core.type_id == expected_type && s.core.signers.contains(&hub.proof_verifier)
                    && decode::<ZkScoreStatement>(&s.core.payload).is_ok_and(|st| {
                        st.sub_id == sub_id && st.bench_id == bench_id && st.suite_root == b.suite_root
                            && st.evaluator_ref == b.evaluator_ref && st.candidate_ref == sub.candidate_ref
                            && st.key_commitment == sub.key_commitment && st.score_ppm == score_ppm && st.fuel_used == fuel_used
                    })
            });
            if !verified { return Err(BAD_PROOF); }
            sub.scored = true;
            state.set(&sk, &sub)?;

            if qualifies_for_bounty(score_ppm, b.threshold_ppm, b.best_score_ppm, b.min_improvement_ppm, fuel_used, b.max_fuel) {
                let remaining = b.bounty_remaining.low();
                let payout = milestone_payout(remaining, score_ppm, b.threshold_ppm, b.target_ppm);
                match sub.key_commitment {
                    None => {
                        b.best_score_ppm = score_ppm;
                        b.best_winner = Some(sub.author);
                        if payout > 0 {
                            b.bounty_remaining = Amount::from_u128(remaining - payout);
                            said.give(q.mine(&mine.me, &hub.asset)?, payout, Goes::One { id: sub.author });
                        }
                        state.set(&bk, &b)?;
                    }
                    Some(commit) => {
                        if payout > 0 {
                            b.bounty_remaining = Amount::from_u128(remaining - payout);
                            b.locked_bounty = Amount::from_u128(payout);
                            b.pending_winner = Some(sub.author);
                            b.pending_key_commitment = Some(commit);
                            b.pending_score_ppm = score_ppm;
                            b.pending_reveal_deadline_ms = q.at_ms.saturating_add(hub.reveal_window_ms);
                            state.set(&bk, &b)?;
                        }
                    }
                }
            }
        }
        (Wish::RevealKey { bench_id, secret_key }, Some(hub)) => {
            let bk = bench_key(&bench_id);
            let mut b = state.get::<Benchmark>(&bk)?.ok_or(NOT_FOUND)?;
            let (Some(winner), Some(commit)) = (b.pending_winner, b.pending_key_commitment) else { return Err(INVALID_KEY); };
            let payout = b.locked_bounty.low();
            if payout == 0 { return Err(INVALID_KEY); }
            if q.at_ms >= b.pending_reveal_deadline_ms { return Err(EXPIRED); }
            if secret_key.is_empty() || secret_key.len() > MAX_REVEAL_KEY_BYTES { return Err(MALFORMED); }
            if sha256(&secret_key) != commit { return Err(INVALID_KEY); }
            b.best_score_ppm = b.pending_score_ppm;
            b.best_winner = Some(winner);
            b.revealed_key = Some(secret_key);
            b.locked_bounty = Amount::ZERO;
            b.pending_winner = None;
            b.pending_key_commitment = None;
            b.pending_score_ppm = 0;
            b.pending_reveal_deadline_ms = 0;
            said.give(q.mine(&mine.me, &hub.asset)?, payout, Goes::One { id: winner });
            state.set(&bk, &b)?;
        }
        (Wish::ForfeitUnrevealed { bench_id }, Some(_)) => {
            let bk = bench_key(&bench_id);
            let mut b = state.get::<Benchmark>(&bk)?.ok_or(NOT_FOUND)?;
            if b.locked_bounty == Amount::ZERO || b.pending_winner.is_none() { return Err(MALFORMED); }
            if q.at_ms < b.pending_reveal_deadline_ms { return Err(NOT_EXPIRED); }
            let restored = b.bounty_remaining.low().checked_add(b.locked_bounty.low()).ok_or(MALFORMED)?;
            b.bounty_remaining = Amount::from_u128(restored);
            b.locked_bounty = Amount::ZERO;
            b.pending_winner = None;
            b.pending_key_commitment = None;
            b.pending_score_ppm = 0;
            b.pending_reveal_deadline_ms = 0;
            state.set(&bk, &b)?;
        }
        (Wish::ReclaimExpired { bench_id }, Some(hub)) => {
            let bk = bench_key(&bench_id);
            let mut b = state.get::<Benchmark>(&bk)?.ok_or(NOT_FOUND)?;
            if q.at_ms < b.deadline_ms { return Err(NOT_EXPIRED); }
            if b.locked_bounty != Amount::ZERO || b.pending_winner.is_some() { return Err(LOCKED); }
            let remaining = b.bounty_remaining.low();
            if remaining == 0 { return Err(NOTHING_TO_RECLAIM); }
            b.bounty_remaining = Amount::ZERO;
            said.give(q.mine(&mine.me, &hub.asset)?, remaining, Goes::One { id: b.sponsor });
            state.set(&bk, &b)?;
        }
        _ => return Err(MALFORMED),
    }
    Ok(said)
}
