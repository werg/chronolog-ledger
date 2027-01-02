//! Curator-operated ZK-verified auto-research and private-task benchmark market (Spec 25).
mod scoring;

use contract::{choice, decode, encode, prefixed, record, sha256, statement_type, yes, Amount, Id, Look, Mine, Needs, No, Question, State, To, Word, WordExt, MALFORMED};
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

fn query_key(bench_id: &Id, principal: &Id) -> Vec<u8> { [&b"q/"[..], &bench_id[..16], &principal[..16]].concat() }

record! { HubConfig { asset: Id = "asset" as "Everything is paid in" (asset), proof_verifier: Id = "proofVerifier" as "Who checks proofs", reveal_window_ms: u64 = "revealWindowMs" as "How long a winner has to show the key" (span), } }
record! {
    Benchmark {
        max_fuel: u64 = "maxFuel",
        sponsor: Id = "sponsor" as "Who pays the bounty",
        query_fee: Amount = "queryFee" as "What a submission costs" (sum "hub:asset"),
        suite_root: Id = "suiteRoot",
        target_ppm: u64 = "targetPpm",
        best_winner: Option<Id> = "bestWinner",
        deadline_ms: u64 = "deadlineMs" as "Until" (time),
        max_queries: u32 = "maxQueries" as "Submissions for each author",
        revealed_key: Option<Rc<[u8]>> = "revealedKey",
        best_score_ppm: u64 = "bestScorePpm",
        evaluator_ref: Id = "evaluatorRef" as "The program that scores",
        locked_bounty: Amount = "lockedBounty" (sum "hub:asset"),
        threshold_ppm: u64 = "thresholdPpm",
        pending_winner: Option<Id> = "pendingWinner",
        bounty_remaining: Amount = "bountyRemaining" (sum "hub:asset"),
        pending_score_ppm: u64 = "pendingScorePpm",
        min_improvement_ppm: u64 = "minImprovementPpm",
        pending_key_commitment: Option<Id> = "pendingKeyCommitment",
        pending_reveal_deadline_ms: u64 = "pendingRevealDeadlineMs" (time),
    }
}
record! { QueryCount { used: u32 = "used", } }
record! { Submission { author: Id = "author", scored: bool = "scored", bench_id: Id = "benchId" as "The benchmark" (row "bench/"), candidate_ref: Id = "candidateRef" as "What is scored", key_commitment: Option<Id> = "keyCommitment", } }
record! {
    ZkScoreStatement {
        sub_id: Id = "subId" as "The submission" (row "sub/"),
        bench_id: Id = "benchId" as "The benchmark" (row "bench/"),
        fuel_used: u64 = "fuelUsed",
        score_ppm: u64 = "scorePpm",
        suite_root: Id = "suiteRoot",
        candidate_ref: Id = "candidateRef" as "What is scored",
        evaluator_ref: Id = "evaluatorRef" as "The program that scores",
        key_commitment: Option<Id> = "keyCommitment",
    }
}

record! {
    /// Canonical score question bound into `place` (`examples/benchmark-demo/run.ts::ScoreQuestion`).
    ScoreQuestion {
        sub_id: Id = "subId" as "The submission" (row "sub/"),
        bench_id: Id = "benchId" as "The benchmark" (row "bench/"),
        max_fuel: u64 = "maxFuel",
        suite_root: Id = "suiteRoot",
        candidate_ref: Id = "candidateRef" as "What is scored",
        evaluator_ref: Id = "evaluatorRef" as "The program that scores",
        key_commitment: Option<Id> = "keyCommitment",
    }
}

fn run_place(log: &Id, domain: &str, question: &ScoreQuestion) -> Id {
    let q_cbor = encode(question);
    let mut preimage = Vec::with_capacity(32 + 4 + domain.len() + q_cbor.len());
    preimage.extend_from_slice(log);
    preimage.extend_from_slice(&(domain.len() as u32).to_be_bytes());
    preimage.extend_from_slice(domain.as_bytes());
    preimage.extend_from_slice(&q_cbor);
    prefixed("chronolog-ledger/benchmark/run/v1", &preimage)
}

struct ParsedEval {
    candidate_ref: Id,
    key_commitment: Option<Id>,
    score_ppm: u64,
    suite_root: Id,
}

fn parse_hex_id(s: &str) -> Option<Id> {
    if s.len() != 64 { return None; }
    let bytes = s.as_bytes();
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = (nibble(bytes[2 * i])? << 4) | nibble(bytes[2 * i + 1])?;
    }
    Some(out)
}

/// Strict parser for the canonical JSON line printed by `crates/examples/evaluator`:
/// `{"candidateRefHex":"<64hex>","keyCommitmentHex":null|"<64hex>","scorePpm":<decimal>,"suiteRootHex":"<64hex>"}`
fn parse_evaluator_stdout(raw: &[u8]) -> Option<ParsedEval> {
    let text = core::str::from_utf8(raw).ok()?.trim();
    let rest = text.strip_prefix("{\"candidateRefHex\":\"")?;
    let (cand_hex, rest) = rest.split_at_checked(64)?;
    let candidate_ref = parse_hex_id(cand_hex)?;
    let rest = rest.strip_prefix("\",\"keyCommitmentHex\":")?;
    let (key_commitment, rest) = if let Some(after) = rest.strip_prefix("null") {
        (None, after)
    } else {
        let rest = rest.strip_prefix('"')?;
        let (key_hex, rest) = rest.split_at_checked(64)?;
        (Some(parse_hex_id(key_hex)?), rest.strip_prefix('"')?)
    };
    let rest = rest.strip_prefix(",\"scorePpm\":")?;
    let comma = rest.find(',')?;
    let score_str = &rest[..comma];
    if score_str.is_empty() || !score_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let score_ppm: u64 = score_str.parse().ok()?;
    if score_ppm > MAX_SCORE_PPM {
        return None;
    }
    let rest = rest[comma..].strip_prefix(",\"suiteRootHex\":\"")?;
    let (suite_hex, rest) = rest.split_at_checked(64)?;
    let suite_root = parse_hex_id(suite_hex)?;
    if rest != "\"}" {
        return None;
    }
    Some(ParsedEval { candidate_ref, key_commitment, score_ppm, suite_root })
}

record! {
    /// What one begins with, and so what its id stands for.
    Opening { asset: Id = "asset" as "Everything is paid in" (asset), proof_verifier: Id = "proofVerifier" as "Who checks proofs", reveal_window_ms: u64 = "revealWindowMs" as "How long a winner has to show the key" (span), }
}
choice! { Wish {
    CreateBenchmark = "createBenchmark" as "Put up a bounty for the best score" {
        bounty: Amount = "bounty" as "The bounty" (sum "hub:asset"), bench_id: Id = "benchId" as "The benchmark" (row "bench/"), max_fuel: u64 = "maxFuel", sponsor: Id = "sponsor" as "Who pays the bounty",
        query_fee: Amount = "queryFee" as "What a submission costs" (sum "hub:asset"), suite_root: Id = "suiteRoot", target_ppm: u64 = "targetPpm", deadline_ms: u64 = "deadlineMs" as "Until" (time),
        max_queries: u32 = "maxQueries" as "Submissions for each author", evaluator_ref: Id = "evaluatorRef" as "The program that scores", threshold_ppm: u64 = "thresholdPpm", min_improvement_ppm: u64 = "minImprovementPpm"
    },
    SubmitEval = "submitEval" as "Submit something to be scored" { sub_id: Id = "subId" as "The submission" (row "sub/"), author: Id = "author" as "Who gets the bounty", bench_id: Id = "benchId" as "The benchmark" (row "bench/"), candidate_ref: Id = "candidateRef" as "What is scored", key_commitment: Option<Id> = "keyCommitment" },
    RecordZkScore = "recordZkScore" as "Record a score that the checker signed" { sub_id: Id = "subId" as "The submission" (row "sub/"), bench_id: Id = "benchId" as "The benchmark" (row "bench/"), fuel_used: u64 = "fuelUsed", score_ppm: u64 = "scorePpm" },
    /// Trustless on-chain `wasm-native/v1` verification via Chronolog's `state.zk_verify`: no `proofVerifier` signature required.
    RecordVerifiedZkScore = "recordVerifiedZkScore" as "Record a score by its proof" { sub_id: Id = "subId" as "The submission" (row "sub/"), bench_id: Id = "benchId" as "The benchmark" (row "bench/"), proof_ref: Id = "proofRef" },
    RevealKey = "revealKey" as "Show the key and take the bounty" { bench_id: Id = "benchId" as "The benchmark" (row "bench/"), secret_key: Rc<[u8]> = "secretKey" },
    ForfeitUnrevealed = "forfeitUnrevealed" as "Drop a winner who did not show the key" { bench_id: Id = "benchId" as "The benchmark" (row "bench/") },
    ReclaimExpired = "reclaimExpired" as "Take back a bounty that nobody won" { bench_id: Id = "benchId" as "The benchmark" (row "bench/") },
} }

contract::rows! { ROWS;
    HUB = "hub": HubConfig,
    bench_key(id) = "bench/": Benchmark as "A benchmark",
    _(rest) = "q/": QueryCount as "Submissions of an author",
    sub_key(id) = "sub/": Submission as "A submission",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS, statements: { ZK_SCORE_STATEMENT_TYPE => ZkScoreStatement } }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    let base = match input.and_then(|b| decode::<Wish>(b).ok()) {
        Some(Wish::RecordVerifiedZkScore { .. }) => 750_000,
        _ => 1_000,
    };
    Needs::of(base, first, input)
}
fn begin(Opening { asset, proof_verifier, reveal_window_ms }: Opening, _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    if reveal_window_ms == 0 { return Err(MALFORMED); }
    state.set(HUB, &HubConfig { asset, proof_verifier, reveal_window_ms })?;
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let hub = state.get::<HubConfig>(HUB)?;
    let mut said = yes();
    match (wish, hub) {
        (
            Wish::CreateBenchmark { bounty, bench_id, max_fuel, sponsor, query_fee, suite_root, target_ppm, deadline_ms, max_queries, evaluator_ref, threshold_ppm, min_improvement_ppm },
            Some(hub),
        ) => {
            if !q.speaks(&sponsor, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            if !bounty.is_u128() || bounty == Amount::ZERO || !query_fee.is_u128() || max_fuel == 0 || max_queries == 0
                || threshold_ppm == 0 || threshold_ppm > target_ppm || target_ppm > MAX_SCORE_PPM || min_improvement_ppm > MAX_SCORE_PPM || deadline_ms <= q.at_ms
            {
                return Err(MALFORMED);
            }
            let bk = bench_key(&bench_id);
            if state.has(&bk) { return Err(ALREADY_EXISTS); }
            said.want(mine.me, hub.asset, bounty.low());
            state.set(&bk, &Benchmark {
                max_fuel, sponsor, query_fee, suite_root, target_ppm, best_winner: None, deadline_ms, max_queries,
                revealed_key: None, best_score_ppm: 0, evaluator_ref, locked_bounty: Amount::ZERO, threshold_ppm,
                pending_winner: None, bounty_remaining: bounty, pending_score_ppm: 0, min_improvement_ppm,
                pending_key_commitment: None, pending_reveal_deadline_ms: 0,
            })?;
        }
        (Wish::SubmitEval { sub_id, author, bench_id, candidate_ref, key_commitment }, Some(hub)) => {
            if !q.speaks(&author, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            let b = state.get::<Benchmark>(&bench_key(&bench_id))?.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms { return Err(EXPIRED); }
            let qk = query_key(&bench_id, &author);
            let used = state.get::<QueryCount>(&qk)?.map_or(0, |c| c.used);
            let next_used = consume_query_budget(used, b.max_queries).ok_or(BUDGET_EXHAUSTED)?;
            let sk = sub_key(&sub_id);
            if state.has(&sk) { return Err(ALREADY_EXISTS); }
            // The fee is the price of the query: the sponsor gets it, from others, and it pays for nothing else
            if author != b.sponsor {
                said.want(b.sponsor, hub.asset, b.query_fee.low());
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
            apply_scored(q, mine, state, &hub, &bk, &mut b, &sk, &mut sub, score_ppm, fuel_used, &mut said)?;
        }
        (Wish::RecordVerifiedZkScore { sub_id, bench_id, proof_ref }, Some(hub)) => {
            let bk = bench_key(&bench_id);
            let mut b = state.get::<Benchmark>(&bk)?.ok_or(NOT_FOUND)?;
            if q.at_ms >= b.deadline_ms { return Err(EXPIRED); }
            let sk = sub_key(&sub_id);
            let mut sub = state.get::<Submission>(&sk)?.ok_or(NOT_FOUND)?;
            if sub.bench_id != bench_id { return Err(MALFORMED); }
            if sub.scored { return Err(ALREADY_EXISTS); }
            if b.pending_winner.is_some() { return Err(LOCKED); }
            let place = run_place(&q.log, &q.domain, &ScoreQuestion {
                sub_id,
                bench_id,
                max_fuel: b.max_fuel,
                suite_root: b.suite_root,
                candidate_ref: sub.candidate_ref,
                evaluator_ref: b.evaluator_ref,
                key_commitment: sub.key_commitment,
            });
            let verified = state.zk_verify(&proof_ref, &place, Some(&b.evaluator_ref), false).ok_or(BAD_PROOF)?;
            if verified.fuel_used > b.max_fuel { return Err(BAD_PROOF); }
            let parsed = parse_evaluator_stdout(&verified.stdout).ok_or(BAD_PROOF)?;
            if parsed.suite_root != b.suite_root
                || parsed.candidate_ref != sub.candidate_ref
                || parsed.key_commitment != sub.key_commitment
            {
                return Err(BAD_PROOF);
            }
            apply_scored(q, mine, state, &hub, &bk, &mut b, &sk, &mut sub, parsed.score_ppm, verified.fuel_used, &mut said)?;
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
            said.pays_out(q.mine(&mine.me, &hub.asset)?, payout, To::Account { owner: winner });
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
            said.pays_out(q.mine(&mine.me, &hub.asset)?, remaining, To::Account { owner: b.sponsor });
            state.set(&bk, &b)?;
        }
        _ => return Err(MALFORMED),
    }
    Ok(said)
}

#[allow(clippy::too_many_arguments)]
fn apply_scored(
    q: &Question,
    mine: &Mine,
    state: &mut State,
    hub: &HubConfig,
    bk: &[u8],
    b: &mut Benchmark,
    sk: &[u8],
    sub: &mut Submission,
    score_ppm: u64,
    fuel_used: u64,
    said: &mut Word,
) -> Result<(), No> {
    sub.scored = true;
    state.set(sk, sub)?;
    if qualifies_for_bounty(score_ppm, b.threshold_ppm, b.best_score_ppm, b.min_improvement_ppm, fuel_used, b.max_fuel) {
        let remaining = b.bounty_remaining.low();
        let payout = milestone_payout(remaining, score_ppm, b.threshold_ppm, b.target_ppm);
        match sub.key_commitment {
            None => {
                b.best_score_ppm = score_ppm;
                b.best_winner = Some(sub.author);
                if payout > 0 {
                    b.bounty_remaining = Amount::from_u128(remaining - payout);
                    said.pays_out(q.mine(&mine.me, &hub.asset)?, payout, To::Account { owner: sub.author });
                }
                state.set(bk, b)?;
            }
            Some(commit) => {
                if payout > 0 {
                    b.bounty_remaining = Amount::from_u128(remaining - payout);
                    b.locked_bounty = Amount::from_u128(payout);
                    b.pending_winner = Some(sub.author);
                    b.pending_key_commitment = Some(commit);
                    b.pending_score_ppm = score_ppm;
                    b.pending_reveal_deadline_ms = q.at_ms.saturating_add(hub.reveal_window_ms);
                    state.set(bk, b)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_evaluator_stdout_both_modes() {
        let cand = "01".repeat(32);
        let key = "02".repeat(32);
        let suite = "03".repeat(32);
        let mode_a = format!("{{\"candidateRefHex\":\"{cand}\",\"keyCommitmentHex\":null,\"scorePpm\":833333,\"suiteRootHex\":\"{suite}\"}}");
        let a = parse_evaluator_stdout(mode_a.as_bytes()).expect("mode A parses");
        assert_eq!(a.candidate_ref, [1u8; 32]);
        assert_eq!(a.key_commitment, None);
        assert_eq!(a.score_ppm, 833_333);
        assert_eq!(a.suite_root, [3u8; 32]);

        let mode_b = format!("{{\"candidateRefHex\":\"{cand}\",\"keyCommitmentHex\":\"{key}\",\"scorePpm\":1000000,\"suiteRootHex\":\"{suite}\"}}\n");
        let b = parse_evaluator_stdout(mode_b.as_bytes()).expect("mode B parses");
        assert_eq!(b.key_commitment, Some([2u8; 32]));
        assert_eq!(b.score_ppm, 1_000_000);

        let too_high = format!("{{\"candidateRefHex\":\"{cand}\",\"keyCommitmentHex\":null,\"scorePpm\":1000001,\"suiteRootHex\":\"{suite}\"}}");
        assert!(parse_evaluator_stdout(too_high.as_bytes()).is_none());
    }
}
