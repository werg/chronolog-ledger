//! A market for computation (Spec 23): a buyer lays down the price, a provider delivers, and what each is owed follows from the tokens used and the time taken.
//!
//! What makes a delivery count depends on the job's tier:
//! 1. the arbitrator signs that it has checked a proof of the run (`zk-receipt/v1`),
//! 2. the arbitrator signs that it has checked the enclave's attestation (`tee-attestation/v1`),
//! 3. nobody signs, the provider's bond stands for it, and until `challenge_ms` have passed anybody may dispute it.
//!
//! The market checks no proof and no attestation itself: it believes its arbitrator, whom whoever begins the market names and everybody in it sees.
//!
//! A job is named by the market, its buyer and the buyer's own count of jobs. So no job's name ever comes again, and a word signed about one says nothing about
//! another, here or in another market. An audit names the market and how many came before it.
//!
//! `compute_sla` has all the arithmetic.
use compute_sla::{
    apply_latency_sla, bill_tokens, bond_required, can_withdraw, effective_bond_bps, lock_bond, slash_split,
};
use contract::account::says;
use contract::{choice, decode, prefixed, record, statement_type, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use std::rc::Rc;

const STATUS_OPEN: u32 = 0;
const STATUS_DELIVERED_PENDING: u32 = 1;
const STATUS_CHALLENGED: u32 = 2;

const NOT_AUTHORIZED: No = No(3);
const NOT_FOUND: No = No(4);
const ALREADY_EXISTS: No = No(5);
const INSUFFICIENT_BOND: No = No(6);
const WRONG_STATE: No = No(7);
const TOO_EARLY: No = No(8);
const TOO_LATE: No = No(9);
const BILLING_INVALID: No = No(10);
const NOT_OFFERED: No = No(11);
const OUT_OF_TURN: No = No(12);

const ZK_RECEIPT_TYPE: &str = "chronolog-ledger/compute/zk-receipt/v1";
const TEE_ATTESTATION_TYPE: &str = "chronolog-ledger/compute/tee-attestation/v1";
const DISPUTE_VERDICT_TYPE: &str = "chronolog-ledger/compute/dispute-verdict/v1";
const FINGERPRINT_AUDIT_TYPE: &str = "chronolog-ledger/compute/fingerprint-audit/v1";

record! {
    /// Stands at `market`.
    MarketConfig {
        asset: Id = "asset",
        /// How long the arbitrator has for a dispute. After that the delivery stands and the challenger has their bond back.
        dispute_ms: u64 = "disputeMs",
        arbitrator: Id = "arbitrator",
        challenge_ms: u64 = "challengeMs",
        /// The challenger's share of a slashed bond.
        challenger_bps: u64 = "challengerBps",
        /// What a challenge costs if it is wrong, as a share of the job's escrow.
        challenge_bond_bps: u64 = "challengeBondBps",
        bond_multiplier_bps: u64 = "bondMultiplierBps",
        /// Maximum failed statistical fingerprint audits before automatic provider suspension (`0` = no auto-suspend).
        max_fingerprint_fails: u64 = "maxFingerprintFails",
    }
}

record! {
    /// Provider collateral and certified on-log reputation state stored at key `b"prov/" || provider_id`.
    Provider {
        bond: Amount = "bond",
        owner: Id = "owner",
        active: bool = "active",
        slashes: u64 = "slashes",
        /// The provider's offer: no job runs longer, and none pays less. Whoever wants no more jobs offers no time.
        longest_ms: u64 = "longestMs",
        sla_misses: u64 = "slaMisses",
        least_per_1k: Amount = "leastPer1k",
        locked_bond: Amount = "lockedBond",
        registered_ms: u64 = "registeredMs",
        completed_jobs: u64 = "completedJobs",
        fingerprint_fails: u64 = "fingerprintFails",
        fingerprint_passes: u64 = "fingerprintPasses",
        total_tokens_served: u64 = "totalTokensServed",
    }
}

record! {
    /// Active compute job stored at key `b"job/" || job_id`.
    Job {
        tier: u32 = "tier",
        buyer: Id = "buyer",
        sla_ms: u64 = "slaMs",
        escrow: Amount = "escrow",
        status: u32 = "status",
        provider: Id = "provider",
        created_ms: u64 = "createdMs",
        max_tokens: u64 = "maxTokens",
        bond_locked: Amount = "bondLocked",
        challenger: Option<Id> = "challenger",
        deadline_ms: u64 = "deadlineMs",
        penalty_bps: u64 = "penaltyBps",
        price_per_1k: Amount = "pricePer1k",
        tokens_used: u64 = "tokensUsed",
        delivered_ms: u64 = "deliveredMs",
        model_digest: Id = "modelDigest",
        challenged_ms: u64 = "challengedMs",
        challenge_bond: Amount = "challengeBond",
        output_commitment: Option<Id> = "outputCommitment",
        prompt_commitment: Id = "promptCommitment",
    }
}

record! {
    /// Signed statement payload for Tier 1 ZK-proven compute (`chronolog-ledger/compute/zk-receipt/v1`).
    ZkReceipt {
        job_id: Id = "jobId",
        tokens_used: u64 = "tokensUsed",
        model_digest: Id = "modelDigest",
        journal_digest: Id = "journalDigest",
        output_commitment: Id = "outputCommitment",
        prompt_commitment: Id = "promptCommitment",
    }
}

record! {
    /// Signed statement payload for Tier 2 TEE-attested compute (`chronolog-ledger/compute/tee-attestation/v1`).
    TeeAttestation {
        seed: u64 = "seed",
        job_id: Id = "jobId",
        tokens_used: u64 = "tokensUsed",
        model_digest: Id = "modelDigest",
        provider_stack: Rc<str> = "providerStack",
        output_commitment: Id = "outputCommitment",
        prompt_commitment: Id = "promptCommitment",
        enclave_measurement: Id = "enclaveMeasurement",
    }
}

record! {
    /// Signed statement payload for Tier 3 dispute adjudication (`chronolog-ledger/compute/dispute-verdict/v1`).
    DisputeVerdict {
        job_id: Id = "jobId",
        evidence_digest: Id = "evidenceDigest",
        provider_cheated: bool = "providerCheated",
    }
}

record! {
    /// Signed statement payload for statistical fingerprint audits (`chronolog-ledger/compute/fingerprint-audit/v1`).
    FingerprintAudit {
        market: Id = "market",
        method: Rc<str> = "method",
        /// How many audits of this provider the market has seen before.
        number: u64 = "number",
        passed: bool = "passed",
        provider: Id = "provider",
        score_ppm: u64 = "scorePpm",
        model_digest: Id = "modelDigest",
        sample_count: u64 = "sampleCount",
        threshold_ppm: u64 = "thresholdPpm",
        evidence_digest: Id = "evidenceDigest",
    }
}

choice! {
    /// Actions accepted by the verified compute market contract.
    Wish {
        Begin = "begin" {
            asset: Id = "asset",
            dispute_ms: u64 = "disputeMs",
            arbitrator: Id = "arbitrator",
            challenge_ms: u64 = "challengeMs",
            challenger_bps: u64 = "challengerBps",
            challenge_bond_bps: u64 = "challengeBondBps",
            bond_multiplier_bps: u64 = "bondMultiplierBps",
            max_fingerprint_fails: u64 = "maxFingerprintFails"
        },
        RegisterProvider = "registerProvider" {
            provider: Id = "provider",
            longest_ms: u64 = "longestMs",
            least_per_1k: Amount = "leastPer1k",
            bond_deposit: Amount = "bondDeposit"
        },
        WithdrawBond = "withdrawBond" {
            amount: Amount = "amount",
            provider: Id = "provider"
        },
        OpenJob = "openJob" {
            tier: u32 = "tier",
            buyer: Id = "buyer",
            sla_ms: u64 = "slaMs",
            escrow: Amount = "escrow",
            /// How many jobs the buyer has opened in this market before.
            number: u64 = "number",
            provider: Id = "provider",
            max_tokens: u64 = "maxTokens",
            deadline_ms: u64 = "deadlineMs",
            penalty_bps: u64 = "penaltyBps",
            price_per_1k: Amount = "pricePer1k",
            model_digest: Id = "modelDigest",
            prompt_commitment: Id = "promptCommitment"
        },
        SettleTier1 = "settleTier1" {
            job_id: Id = "jobId",
            tokens_used: u64 = "tokensUsed",
            output_commitment: Id = "outputCommitment"
        },
        Deliver = "deliver" {
            job_id: Id = "jobId",
            tokens_used: u64 = "tokensUsed",
            output_commitment: Id = "outputCommitment"
        },
        Finalize = "finalize" {
            job_id: Id = "jobId"
        },
        Challenge = "challenge" {
            job_id: Id = "jobId",
            challenger: Id = "challenger"
        },
        ResolveDispute = "resolveDispute" {
            job_id: Id = "jobId",
            provider_cheated: bool = "providerCheated"
        },
        RefundExpired = "refundExpired" {
            job_id: Id = "jobId"
        },
        RecordFingerprintAudit = "recordFingerprintAudit" {
            passed: bool = "passed",
            provider: Id = "provider"
        },
    }
}

fn prov_key(id: &Id) -> Vec<u8> {
    [b"prov/", &id[..]].concat()
}

fn job_key(id: &Id) -> Vec<u8> {
    [b"job/", &id[..]].concat()
}

fn buyer_key(id: &Id) -> Vec<u8> {
    [b"buyer/", &id[..]].concat()
}

fn job_id(market: &Id, buyer: &Id, number: u64) -> Id {
    prefixed("chronolog-ledger/compute/job/v1", &[&market[..], buyer, &number.to_be_bytes()].concat())
}

fn passed(from_ms: u64, duration_ms: u64, now_ms: u64) -> bool {
    from_ms <= now_ms && duration_ms <= now_ms - from_ms
}

fn pay(q: &Question, yes: &mut Yes, asset: &Id, to: Id, amount: u128) -> Result<(), No> {
    if amount > 0 {
        yes.give(q.mine(asset)?, amount, Goes::One { id: to });
    }
    Ok(())
}

fn record_completion(p: &mut Provider, tokens_used: u64, elapsed_ms: u64, sla_ms: u64) {
    p.completed_jobs = p.completed_jobs.saturating_add(1);
    p.total_tokens_served = p.total_tokens_served.saturating_add(tokens_used);
    if elapsed_ms > sla_ms {
        p.sla_misses = p.sla_misses.saturating_add(1);
    }
}

fn has_zk_receipt(q: &Question, verifier: &Id, job_id: &Id, job: &Job, tokens_used: u64, output_commitment: &Id) -> bool {
    let kind = statement_type(ZK_RECEIPT_TYPE);
    q.statements.iter().any(|s| {
        s.core.type_id == kind
            && s.core.signers.contains(verifier)
            && decode::<ZkReceipt>(&s.core.payload).is_ok_and(|r| {
                r.job_id == *job_id
                    && r.model_digest == job.model_digest
                    && r.prompt_commitment == job.prompt_commitment
                    && r.output_commitment == *output_commitment
                    && r.tokens_used == tokens_used
            })
    })
}

fn has_tee_attestation(q: &Question, verifier: &Id, job_id: &Id, job: &Job, tokens_used: u64, output_commitment: &Id) -> bool {
    let kind = statement_type(TEE_ATTESTATION_TYPE);
    q.statements.iter().any(|s| {
        s.core.type_id == kind
            && s.core.signers.contains(verifier)
            && decode::<TeeAttestation>(&s.core.payload).is_ok_and(|a| {
                a.job_id == *job_id
                    && a.model_digest == job.model_digest
                    && a.prompt_commitment == job.prompt_commitment
                    && a.output_commitment == *output_commitment
                    && a.tokens_used == tokens_used
                    && !a.provider_stack.is_empty()
            })
    })
}

fn has_dispute_verdict(q: &Question, arbitrator: &Id, job_id: &Id, provider_cheated: bool) -> bool {
    let kind = statement_type(DISPUTE_VERDICT_TYPE);
    q.statements.iter().any(|s| {
        s.core.type_id == kind
            && s.core.signers.contains(arbitrator)
            && decode::<DisputeVerdict>(&s.core.payload)
                .is_ok_and(|v| v.job_id == *job_id && v.provider_cheated == provider_cheated)
    })
}

fn has_fingerprint_audit(q: &Question, auditor: &Id, provider: &Id, number: u64, audit_passed: bool) -> bool {
    let kind = statement_type(FINGERPRINT_AUDIT_TYPE);
    q.statements.iter().any(|s| {
        s.core.type_id == kind
            && s.core.signers.contains(auditor)
            && decode::<FingerprintAudit>(&s.core.payload).is_ok_and(|a| {
                a.market == q.me
                    && a.provider == *provider
                    && a.number == number
                    && a.passed == audit_passed
                    && !a.method.is_empty()
                    && a.sample_count > 0
                    && (a.score_ppm <= a.threshold_ppm) == a.passed
            })
    })
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (market_at, market) = q.own::<MarketConfig>(b"market")?;
    let mut yes = Yes::default();
    match (wish, market) {
        (
            Wish::Begin {
                asset,
                dispute_ms,
                arbitrator,
                challenge_ms,
                challenger_bps,
                challenge_bond_bps,
                bond_multiplier_bps,
                max_fingerprint_fails,
            },
            None,
        ) => {
            // Where one can challenge, that costs something and ends
            if challenger_bps > 10_000 || (challenge_ms > 0 && (dispute_ms == 0 || challenge_bond_bps == 0)) {
                return Err(MALFORMED);
            }
            yes.put(
                market_at,
                &MarketConfig {
                    asset,
                    dispute_ms,
                    arbitrator,
                    challenge_ms,
                    challenger_bps,
                    challenge_bond_bps,
                    bond_multiplier_bps,
                    max_fingerprint_fails,
                },
            );
        }
        (Wish::Begin { .. }, Some(_)) | (_, None) => return Err(MALFORMED),
        (wish, Some(cfg)) => handle(q, &cfg, wish, &mut yes)?,
    }
    Ok(yes)
}

fn handle(q: &Question, cfg: &MarketConfig, wish: Wish, yes: &mut Yes) -> Result<(), No> {
    match wish {
        Wish::Begin { .. } => return Err(MALFORMED),
        Wish::RegisterProvider { provider, longest_ms, least_per_1k, bond_deposit } => {
            if !says(q, &provider) {
                return Err(NOT_AUTHORIZED);
            }
            if !bond_deposit.is_u128() {
                return Err(MALFORMED);
            }
            let (prov_at, existing) = q.own::<Provider>(&prov_key(&provider))?;
            let deposit = bond_deposit.low();
            let updated = match existing {
                None => Provider {
                    bond: bond_deposit,
                    owner: provider,
                    active: true,
                    slashes: 0,
                    longest_ms,
                    sla_misses: 0,
                    least_per_1k,
                    locked_bond: Amount::ZERO,
                    registered_ms: q.at_ms,
                    completed_jobs: 0,
                    fingerprint_fails: 0,
                    fingerprint_passes: 0,
                    total_tokens_served: 0,
                },
                Some(mut p) => {
                    if p.owner != provider {
                        return Err(NOT_AUTHORIZED);
                    }
                    if !p.active {
                        return Err(WRONG_STATE);
                    }
                    let next_bond = p.bond.low().checked_add(deposit).ok_or(MALFORMED)?;
                    p.bond = Amount::from_u128(next_bond);
                    p.longest_ms = longest_ms;
                    p.least_per_1k = least_per_1k;
                    p
                }
            };
            yes.want(cfg.asset, deposit);
            yes.put(prov_at, &updated);
        }
        Wish::WithdrawBond { amount, provider } => {
            if !says(q, &provider) {
                return Err(NOT_AUTHORIZED);
            }
            if !amount.is_u128() || amount.low() == 0 {
                return Err(MALFORMED);
            }
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&provider))? else {
                return Err(NOT_FOUND);
            };
            if p.owner != provider {
                return Err(NOT_AUTHORIZED);
            }
            let next_bond = can_withdraw(p.bond.low(), p.locked_bond.low(), amount.low()).ok_or(INSUFFICIENT_BOND)?;
            p.bond = Amount::from_u128(next_bond);
            yes.put(prov_at, &p);
            pay(q, yes, &cfg.asset, provider, amount.low())?;
        }
        Wish::OpenJob {
            tier,
            buyer,
            sla_ms,
            escrow,
            number,
            provider,
            max_tokens,
            deadline_ms,
            penalty_bps,
            price_per_1k,
            model_digest,
            prompt_commitment,
        } => {
            if !says(q, &buyer) {
                return Err(NOT_AUTHORIZED);
            }
            if !(1..=3).contains(&tier)
                || !price_per_1k.is_u128()
                || !escrow.is_u128()
                || escrow.low() == 0
                || deadline_ms <= q.at_ms
                || penalty_bps > 10_000
            {
                return Err(MALFORMED);
            }
            if bill_tokens(max_tokens, max_tokens, price_per_1k.low(), escrow.low()).is_none() {
                return Err(BILLING_INVALID);
            }
            let (count_at, count) = q.own::<u64>(&buyer_key(&buyer))?;
            if count.unwrap_or(0) != number {
                return Err(OUT_OF_TURN);
            }
            yes.put(count_at, &number.checked_add(1).ok_or(MALFORMED)?);
            let (job_at, None) = q.own::<Job>(&job_key(&job_id(&q.me, &buyer, number)))? else {
                return Err(ALREADY_EXISTS);
            };
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&provider))? else {
                return Err(NOT_FOUND);
            };
            if !p.active {
                return Err(NOT_FOUND);
            }
            if deadline_ms - q.at_ms > p.longest_ms || price_per_1k < p.least_per_1k {
                return Err(NOT_OFFERED);
            }
            let bond_locked = if tier == 3 {
                let eff_bps = effective_bond_bps(cfg.bond_multiplier_bps, p.slashes, p.fingerprint_fails);
                let need = bond_required(escrow.low(), eff_bps).ok_or(MALFORMED)?;
                let next_locked = lock_bond(p.bond.low(), p.locked_bond.low(), need).ok_or(INSUFFICIENT_BOND)?;
                p.locked_bond = Amount::from_u128(next_locked);
                yes.put(prov_at, &p);
                need
            } else {
                0
            };
            yes.want(cfg.asset, escrow.low());
            yes.put(
                job_at,
                &Job {
                    tier,
                    buyer,
                    sla_ms,
                    escrow,
                    status: STATUS_OPEN,
                    provider,
                    created_ms: q.at_ms,
                    max_tokens,
                    bond_locked: Amount::from_u128(bond_locked),
                    challenger: None,
                    deadline_ms,
                    penalty_bps,
                    price_per_1k,
                    tokens_used: 0,
                    delivered_ms: 0,
                    model_digest,
                    challenged_ms: 0,
                    challenge_bond: Amount::ZERO,
                    output_commitment: None,
                    prompt_commitment,
                },
            );
        }
        Wish::SettleTier1 {
            job_id,
            tokens_used,
            output_commitment,
        } => {
            let (job_at, Some(job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            if job.tier != 1 || job.status != STATUS_OPEN {
                return Err(WRONG_STATE);
            }
            if q.at_ms >= job.deadline_ms {
                return Err(TOO_LATE);
            }
            if !has_zk_receipt(q, &cfg.arbitrator, &job_id, &job, tokens_used, &output_commitment) {
                return Err(NOT_AUTHORIZED);
            }
            let (base_pay, base_refund) =
                bill_tokens(tokens_used, job.max_tokens, job.price_per_1k.low(), job.escrow.low())
                    .ok_or(BILLING_INVALID)?;
            let elapsed_ms = q.at_ms.saturating_sub(job.created_ms);
            let (provider_pay, buyer_refund) =
                apply_latency_sla(base_pay, base_refund, elapsed_ms, job.sla_ms, job.penalty_bps);
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&job.provider))? else {
                return Err(NOT_FOUND);
            };
            record_completion(&mut p, tokens_used, elapsed_ms, job.sla_ms);
            yes.put(prov_at, &p);
            pay(q, yes, &cfg.asset, job.provider, provider_pay)?;
            pay(q, yes, &cfg.asset, job.buyer, buyer_refund)?;
            yes.drop(job_at);
        }
        Wish::Deliver {
            job_id,
            tokens_used,
            output_commitment,
        } => {
            let (job_at, Some(mut job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            if (job.tier != 2 && job.tier != 3) || job.status != STATUS_OPEN {
                return Err(WRONG_STATE);
            }
            if q.at_ms >= job.deadline_ms {
                return Err(TOO_LATE);
            }
            let (base_pay, base_refund) =
                bill_tokens(tokens_used, job.max_tokens, job.price_per_1k.low(), job.escrow.low())
                    .ok_or(BILLING_INVALID)?;
            if job.tier == 2 {
                if !has_tee_attestation(q, &cfg.arbitrator, &job_id, &job, tokens_used, &output_commitment) {
                    return Err(NOT_AUTHORIZED);
                }
                if cfg.challenge_ms == 0 {
                    let elapsed_ms = q.at_ms.saturating_sub(job.created_ms);
                    let (provider_pay, buyer_refund) =
                        apply_latency_sla(base_pay, base_refund, elapsed_ms, job.sla_ms, job.penalty_bps);
                    let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&job.provider))? else {
                        return Err(NOT_FOUND);
                    };
                    record_completion(&mut p, tokens_used, elapsed_ms, job.sla_ms);
                    yes.put(prov_at, &p);
                    pay(q, yes, &cfg.asset, job.provider, provider_pay)?;
                    pay(q, yes, &cfg.asset, job.buyer, buyer_refund)?;
                    yes.drop(job_at);
                    return Ok(());
                }
            } else if !says(q, &job.provider) {
                return Err(NOT_AUTHORIZED);
            }
            job.status = STATUS_DELIVERED_PENDING;
            job.delivered_ms = q.at_ms;
            job.tokens_used = tokens_used;
            job.output_commitment = Some(output_commitment);
            yes.put(job_at, &job);
        }
        Wish::Finalize { job_id } => {
            let (job_at, Some(job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            // A delivery stands if nobody disputed it in time, or if the arbitrator said nothing about it in theirs
            let over = match job.status {
                STATUS_DELIVERED_PENDING => passed(job.delivered_ms, cfg.challenge_ms, q.at_ms),
                STATUS_CHALLENGED => passed(job.challenged_ms, cfg.dispute_ms, q.at_ms),
                _ => return Err(WRONG_STATE),
            };
            if !over {
                return Err(TOO_EARLY);
            }
            if let Some(challenger) = job.challenger {
                pay(q, yes, &cfg.asset, challenger, job.challenge_bond.low())?;
            }
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&job.provider))? else {
                return Err(NOT_FOUND);
            };
            let locked = job.bond_locked.low();
            if locked > 0 {
                let next_locked = p.locked_bond.low().checked_sub(locked).ok_or(MALFORMED)?;
                p.locked_bond = Amount::from_u128(next_locked);
            }
            let (base_pay, base_refund) =
                bill_tokens(job.tokens_used, job.max_tokens, job.price_per_1k.low(), job.escrow.low())
                    .ok_or(BILLING_INVALID)?;
            let elapsed_ms = job.delivered_ms.saturating_sub(job.created_ms);
            let (provider_pay, buyer_refund) =
                apply_latency_sla(base_pay, base_refund, elapsed_ms, job.sla_ms, job.penalty_bps);
            record_completion(&mut p, job.tokens_used, elapsed_ms, job.sla_ms);
            yes.put(prov_at, &p);
            pay(q, yes, &cfg.asset, job.provider, provider_pay)?;
            pay(q, yes, &cfg.asset, job.buyer, buyer_refund)?;
            yes.drop(job_at);
        }
        Wish::Challenge { job_id, challenger } => {
            if !says(q, &challenger) {
                return Err(NOT_AUTHORIZED);
            }
            let (job_at, Some(mut job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            if job.status != STATUS_DELIVERED_PENDING {
                return Err(WRONG_STATE);
            }
            if passed(job.delivered_ms, cfg.challenge_ms, q.at_ms) {
                return Err(TOO_LATE);
            }
            // Whoever lost to their own dispute would take part of the slashed bond back
            if challenger == job.provider {
                return Err(NOT_AUTHORIZED);
            }
            let bond = bond_required(job.escrow.low(), cfg.challenge_bond_bps).ok_or(MALFORMED)?;
            yes.want(cfg.asset, bond);
            job.status = STATUS_CHALLENGED;
            job.challenger = Some(challenger);
            job.challenged_ms = q.at_ms;
            job.challenge_bond = Amount::from_u128(bond);
            yes.put(job_at, &job);
        }
        Wish::ResolveDispute {
            job_id,
            provider_cheated,
        } => {
            let (job_at, Some(job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            if job.status != STATUS_CHALLENGED {
                return Err(WRONG_STATE);
            }
            let challenger = job.challenger.ok_or(MALFORMED)?;
            if !says(q, &cfg.arbitrator) && !has_dispute_verdict(q, &cfg.arbitrator, &job_id, provider_cheated) {
                return Err(NOT_AUTHORIZED);
            }
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&job.provider))? else {
                return Err(NOT_FOUND);
            };
            let locked = job.bond_locked.low();
            if provider_cheated {
                if locked > 0 {
                    let next_locked = p.locked_bond.low().checked_sub(locked).ok_or(MALFORMED)?;
                    let next_bond = p.bond.low().checked_sub(locked).ok_or(MALFORMED)?;
                    p.locked_bond = Amount::from_u128(next_locked);
                    p.bond = Amount::from_u128(next_bond);
                }
                p.slashes = p.slashes.saturating_add(1);
                yes.put(prov_at, &p);
                let (buyer_payout, challenger_reward, provider_rem) =
                    slash_split(locked, job.escrow.low(), cfg.challenger_bps);
                let challenger_total = challenger_reward
                    .checked_add(job.challenge_bond.low())
                    .ok_or(MALFORMED)?;
                pay(q, yes, &cfg.asset, job.buyer, buyer_payout)?;
                pay(q, yes, &cfg.asset, challenger, challenger_total)?;
                pay(q, yes, &cfg.asset, job.provider, provider_rem)?;
            } else {
                if locked > 0 {
                    let next_locked = p.locked_bond.low().checked_sub(locked).ok_or(MALFORMED)?;
                    p.locked_bond = Amount::from_u128(next_locked);
                }
                let (base_pay, base_refund) =
                    bill_tokens(job.tokens_used, job.max_tokens, job.price_per_1k.low(), job.escrow.low())
                        .ok_or(BILLING_INVALID)?;
                let elapsed_ms = job.delivered_ms.saturating_sub(job.created_ms);
                let (provider_pay, buyer_refund) =
                    apply_latency_sla(base_pay, base_refund, elapsed_ms, job.sla_ms, job.penalty_bps);
                record_completion(&mut p, job.tokens_used, elapsed_ms, job.sla_ms);
                yes.put(prov_at, &p);
                let provider_total = provider_pay
                    .checked_add(job.challenge_bond.low())
                    .ok_or(MALFORMED)?;
                pay(q, yes, &cfg.asset, job.provider, provider_total)?;
                pay(q, yes, &cfg.asset, job.buyer, buyer_refund)?;
            }
            yes.drop(job_at);
        }
        Wish::RefundExpired { job_id } => {
            let (job_at, Some(job)) = q.own::<Job>(&job_key(&job_id))? else {
                return Err(NOT_FOUND);
            };
            if job.status != STATUS_OPEN {
                return Err(WRONG_STATE);
            }
            if q.at_ms < job.deadline_ms {
                return Err(TOO_EARLY);
            }
            let locked = job.bond_locked.low();
            if locked > 0 {
                let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&job.provider))? else {
                    return Err(NOT_FOUND);
                };
                let next_locked = p.locked_bond.low().checked_sub(locked).ok_or(MALFORMED)?;
                p.locked_bond = Amount::from_u128(next_locked);
                yes.put(prov_at, &p);
            }
            pay(q, yes, &cfg.asset, job.buyer, job.escrow.low())?;
            yes.drop(job_at);
        }
        Wish::RecordFingerprintAudit {
            passed: audit_passed,
            provider,
        } => {
            let (prov_at, Some(mut p)) = q.own::<Provider>(&prov_key(&provider))? else {
                return Err(NOT_FOUND);
            };
            let number = p.fingerprint_passes.saturating_add(p.fingerprint_fails);
            if !has_fingerprint_audit(q, &cfg.arbitrator, &provider, number, audit_passed) {
                return Err(NOT_AUTHORIZED);
            }
            if audit_passed {
                p.fingerprint_passes = p.fingerprint_passes.saturating_add(1);
            } else {
                p.fingerprint_fails = p.fingerprint_fails.saturating_add(1);
                if cfg.max_fingerprint_fails > 0 && p.fingerprint_fails >= cfg.max_fingerprint_fails {
                    p.active = false;
                }
            }
            yes.put(prov_at, &p);
        }
    }
    Ok(())
}
