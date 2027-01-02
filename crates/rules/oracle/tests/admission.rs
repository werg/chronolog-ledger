//! End-to-end integration and 2,000-ask randomized invariant tests for `crates/contracts/admission`
//! running the compiled `admission.wasm` through the full 3-layer ledger (`rules` + `book` + `wasmi`),
//! covering every ask and refusal in Design T §6.4 & §3.3.1 (including `return`, `appeal`,
//! exact `pays` with `fund`/`spill`, non-locking config bounds & 4,096 B limit, `judge_offer` &
//! `seat_judge`, 10-minute clock guard, self-signed `found`, ordered `decide`), 16-field `ShownZk`
//! (U-B), and all 8 laws.
mod common;

use admission::{
    case_key, challenge_case_id, challenge_purpose, challenge_scope, decided_key, founder_key,
    fresh_key, key_key, kid_key, layer_key, mark_key, paid_key, place_key, set_admitted_key,
    set_counted_key, set_tenured_key, who_key, BondStatus, CaseRecord, Challenger, Config,
    ConfigPatch, DecisionStatus, DecisionWhat, FounderOffer, FounderOpening, Ground, Judge,
    MoneyState, Opening, PayCaps, PayRole, Place, PlaceStatus, SetEntry, ShownDecision,
    ShownFirstDecision, ShownInspect, ShownPay, ShownVerdict, Sink, TreeState, VerdictOutcome,
    VoucherTag, Wish, ZkConfig, ALREADY_APPEALED, ALREADY_CONFIRMED, ALREADY_PAID, ALREADY_TAKEN,
    BAD_JUDGE, BAD_VERDICT, BAD_ZK, BASE_STEP_TOO_LARGE, CANNOT_CHALLENGE, CANNOT_LEAVE,
    CANNOT_REKEY, CANNOT_RETURN, CANNOT_VOUCH, CAN_BE_FROZEN, CASE_MISMATCH, CONFIG_KEY,
    DEPOSIT_TOO_LOW, EPOCH_NOT_MOVED, EXPIRE_MS, FUTURE_ROOT, JUDGE_OFFER_KEY, KEY_MISMATCH,
    KEY_TAKEN, MARK_USED, MAX_CONFIG_BYTES, MONEY_KEY, NOTHING_TO_DO, NOT_ALLOWED, NOT_COUNTED,
    NOT_FINAL,
    NOT_FOUND, NOT_ORPHAN, NOT_READY, NO_CASE, NO_JUDGE, NO_PLACE, OLD_ZK_ROOT, OVERPAID,
    PAYS_TOO_LOW, PAY_OVER_CAP, POOL_SHORT, STALE_ROOT, TOO_DEEP, TOO_EARLY, TOO_FEW_FOUNDERS,
    TOO_LATE, TOO_MANY_CHALLENGES, TREE_KEY, WHO_TAKEN, WRONG_DECISION, ZK_DISABLED, ZK_NOT_ASKED,
};
use admission_rules::{
    excess, is_counted, is_seasoned, min_pool_most, price, Ancestor, BARRED_FOREVER,
    HOUR_MS, MAX_BASE, MAX_CLOCK_AHEAD_MS, MAX_CONFIG_NOTICE_MS, MAX_EPOCH_MS, MAX_VERIFIER_BYTES,
    MAX_ZK_ROOT_AGE_MS, MIN_CONFIG_NOTICE_MS, MIN_EPOCH_MS, MIN_ZK_ROOT_AGE_MS,
};
use book::imports::{PathStep, ShownEntryRow, ShownFrom, ShownPart, ShownZk};
use common::*;
use contract::No;
use std::collections::{BTreeMap, BTreeSet};

const DAY_MS: u64 = 86_400_000;
const EPOCH_MS: u64 = 28 * DAY_MS;
const CONFIG_NOTICE_MS: u64 = 7 * DAY_MS;
const BASE: u128 = 1_000;
const POOL_MOST: u128 = 50_000;
const COUNTED_COHORT_MASK: u64 = 1u64 << 3;
const ASK_FUEL: u32 = 20_000;

fn no(code: No) -> String {
    format!("no:{}", code.0)
}

fn id_of(tag: u8, n: u32) -> Id {
    let mut pre = [0u8; 5];
    pre[0] = tag;
    pre[1..].copy_from_slice(&n.to_be_bytes());
    sha256(&pre)
}

fn person_who(n: u32) -> Id {
    id_of(1, n)
}
fn person_key(n: u32) -> Id {
    id_of(2, n)
}
fn person_card(n: u32) -> Id {
    id_of(3, n)
}
fn sink_owner() -> Id {
    id_of(4, 1)
}
fn gov_judge() -> Judge {
    Judge {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("gov").unwrap() },
        prefix: vec![PathStep::Text { value: "topic".into() }, PathStep::Text { value: "gov".into() }],
    }
}
fn other_judge() -> Judge {
    Judge {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("evil").unwrap() },
        prefix: vec![PathStep::Text { value: "topic".into() }, PathStep::Text { value: "gov".into() }],
    }
}
fn default_zk_config() -> ZkConfig {
    ZkConfig {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("authority").unwrap() },
        verifier: "plonky3/v1".into(),
        anchor_path: vec![PathStep::Text { value: "seats".into() }],
        max_root_age_ms: 14 * DAY_MS,
        counted_cohort_mask: COUNTED_COHORT_MASK,
    }
}
fn default_pay_caps() -> PayCaps {
    PayCaps {
        inspector: Amount::of(500),
        juror: Amount::of(200),
        random: Amount::of(300),
    }
}
fn founders(n: u32) -> Vec<FounderOpening> {
    (0..n).map(|i| FounderOpening { who: person_who(i), key: person_key(i), card: person_card(i) }).collect()
}
fn default_opening(asset: Id, judge: Judge) -> Opening {
    Opening {
        zk: Some(default_zk_config()),
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset,
        judge,
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(POOL_MOST),
        config_notice_ms: CONFIG_NOTICE_MS,
    }
}
fn empty_patch() -> ConfigPatch {
    ConfigPatch {
        zk: None,
        pay: None,
        base: None,
        sink: None,
        judge: None,
        clear_zk: false,
        pool_most: None,
        config_notice_ms: None,
        clear_judge_offer: false,
    }
}

fn show_judge_raw(judge: &Judge, suffix: Vec<PathStep>, raw: Vec<u8>, through_ms: Option<u64>) -> ShownPart {
    let mut path = judge.prefix.clone();
    path.extend(suffix);
    ShownPart {
        of: judge.of.clone(),
        root: sha256(&raw),
        through_ms,
        rows: vec![ShownEntryRow { path, taken: None, value: Some(raw.into()) }],
        zk: None,
    }
}

fn show_judge_row<T: Cbor>(judge: &Judge, suffix: Vec<PathStep>, val: &T, through_ms: Option<u64>) -> ShownPart {
    show_judge_raw(judge, suffix, encode(val), through_ms)
}

fn show_verdict(judge: &Judge, case: Id, v: &ShownVerdict, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "cases".into() }, PathStep::Bytes { value: case.as_slice().into() }],
        v,
        through_ms,
    )
}
fn show_first(judge: &Judge, case: Id, f: &ShownFirstDecision, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "first".into() }, PathStep::Bytes { value: case.as_slice().into() }],
        f,
        through_ms,
    )
}
fn show_inspect(judge: &Judge, case: Id, insp: &ShownInspect, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "inspect".into() }, PathStep::Bytes { value: case.as_slice().into() }],
        insp,
        through_ms,
    )
}
fn show_pay(judge: &Judge, case: Id, to: Id, sp: &ShownPay, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![
            PathStep::Text { value: "pay".into() },
            PathStep::Bytes { value: case.as_slice().into() },
            PathStep::Bytes { value: to.as_slice().into() },
        ],
        sp,
        through_ms,
    )
}
fn show_decision(judge: &Judge, n: u32, d: &ShownDecision, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "decision".into() }, PathStep::Bytes { value: n.to_be_bytes().as_slice().into() }],
        d,
        through_ms,
    )
}
fn show_decision_raw(judge: &Judge, n: u32, raw: Vec<u8>, through_ms: Option<u64>) -> ShownPart {
    show_judge_raw(
        judge,
        vec![PathStep::Text { value: "decision".into() }, PathStep::Bytes { value: n.to_be_bytes().as_slice().into() }],
        raw,
        through_ms,
    )
}
fn show_accepts(judge: &Judge, contract_id: Id, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "accepts".into() }, PathStep::Bytes { value: contract_id.as_slice().into() }],
        &true,
        through_ms,
    )
}

fn make_zk_part(
    of: ShownFrom,
    through_ms: Option<u64>,
    verifier: &str,
    shape: &str,
    anchor_path: Vec<PathStep>,
    cohorts_mask: u64,
    valid_at_minute: u64,
    secret_before_minute: u64,
    member_since_max_minute: u64,
    scope: Id,
    purpose: Id,
    mark: Id,
) -> ShownPart {
    ShownPart {
        of,
        root: [0x99; 32],
        through_ms,
        rows: vec![],
        zk: Some(ShownZk {
            to: 0,
            mark,
            depth: 12,
            least: Amount::ZERO,
            scope,
            shape: shape.into(),
            taken: None,
            msg_kind: 0,
            purpose: purpose.as_slice().into(),
            list_root: [0x77; 32],
            verifier: verifier.into(),
            anchor_path,
            cohorts_mask,
            valid_at_minute,
            secret_before_minute,
            member_since_max_minute,
        }),
    }
}

struct Harness {
    ledger: Ledger,
    program_id: Id,
    obedient_id: Id,
    at: Id,
    asset: Id,
    judge: Judge,
    begun_ms: u64,
    seq: u64,
}

impl Harness {
    /// Open an admission contract without claiming any founders or seating the offered judge yet.
    fn new_unclaimed(opening_override: Option<Opening>, salt: u8) -> Self {
        let program = module("admission");
        let obedient = module("obedient");
        let program_id = sha256(&program);
        let obedient_id = sha256(&obedient);
        let mut ledger = Ledger::new(&[program, obedient]);
        ledger.now = 1_000 * DAY_MS;
        let asset = gold();
        for i in 0..200u32 {
            let row = Balance { amount: Amount::from_u128(100_000_000_000_000u128) }.row().unwrap();
            ledger.is.state.book.insert((Topic::Account(person_who(i)), Table::Balances, asset.to_vec()), row);
        }
        let opening = opening_override.unwrap_or_else(|| default_opening(asset, gov_judge()));
        let judge = opening.judge.clone();
        let first_bytes: Bytes = encode(&opening).into();
        let salt_id = [salt; 32];
        let at = account_id(&First { salt: salt_id, input: first_bytes.clone(), program: program_id });
        let begun_ms = ledger.now;
        let mut h = Self { ledger, program_id, obedient_id, at, asset, judge, begun_ms, seq: 1 };
        let open_ask = Ask {
            at,
            fuel: ASK_FUEL,
            pays: vec![],
            first: Some(Begins { salt: salt_id, input: first_bytes }),
            input: None,
            reads: vec![],
            brings: None,
            program: program_id,
            max_gives: None,
            for_signers: None,
        };
        let code = h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![open_ask], &[]);
        assert_eq!(code, "accepted", "opening must succeed");
        h
    }

    /// Open a contract, have every named opening founder sign `found`, and seat the opening judge via `seat_judge`.
    fn new(opening_override: Option<Opening>, salt: u8) -> Self {
        let founder_list = opening_override
            .as_ref()
            .map(|o| o.founders.clone())
            .unwrap_or_else(|| founders(7));
        let mut h = Self::new_unclaimed(opening_override, salt);
        for f in &founder_list {
            assert_eq!(h.found(f.who, f.key), "accepted", "opening founder must claim via found");
        }
        let j = h.judge.clone();
        let now = h.ledger.now;
        assert_eq!(h.seat_judge(&j, Some(now)), "accepted", "opening judge must seat via seat_judge");
        h
    }

    fn next_once(&mut self, at: Id) -> Once {
        let s = self.seq;
        self.seq += 1;
        let mut id = [0u8; 32];
        id[0..4].copy_from_slice(&[0xff; 4]);
        id[4..12].copy_from_slice(&s.to_be_bytes());
        Once { at, id }
    }

    fn fund_account(&mut self, owner: Id, amount: u128) {
        let row = Balance { amount: Amount::from_u128(amount) }.row().unwrap();
        self.ledger.is.state.book.insert((Topic::Account(owner), Table::Balances, self.asset.to_vec()), row);
    }

    fn set_time(&mut self, ms: u64) {
        self.ledger.now = ms;
    }

    fn set_epoch(&mut self, ep: u32) {
        self.ledger.now = self.begun_ms + u64::from(ep) * EPOCH_MS;
    }

    fn submit_with_tx(
        &mut self,
        once_at: Id,
        mut signers: Vec<Id>,
        from: Vec<Source>,
        gives: Vec<Give>,
        asks: Vec<Ask>,
        shown: &[ShownPart],
    ) -> (String, Id) {
        signers.sort();
        signers.dedup();
        let d = Deal {
            asks,
            log_id: LOG,
            domain_id: domain(),
            once: self.next_once(once_at),
            shows: book::imports::size(shown) as u32,
            definitions: vec![],
            from,
            gives,
            wants: vec![],
            statements: vec![],
            valid_from_ms: None,
            valid_until_ms: None,
            signers,
        };
        let tx = d.tx_id(&NOTHING_TOLD);
        let payload = pack_deal(d, vec![]);
        let fact_id = sha256(&payload);
        let at_ms = self.ledger.now;
        let ran = self
            .ledger
            .is
            .run(RULES_MOD, &self.ledger.config, at_ms, fact_id, None, &payload, shown, &[], &DOUBLE)
            .unwrap();
        (ran.code, tx)
    }

    fn submit(
        &mut self,
        once_at: Id,
        signers: Vec<Id>,
        from: Vec<Source>,
        gives: Vec<Give>,
        asks: Vec<Ask>,
        shown: &[ShownPart],
    ) -> String {
        self.submit_with_tx(once_at, signers, from, gives, asks, shown).0
    }

    fn ask_wish(&self, wish: &Wish, pays: Vec<Pays>) -> Ask {
        Ask {
            at: self.at,
            fuel: ASK_FUEL,
            pays,
            first: None,
            input: Some(encode(wish).into()),
            reads: vec![],
            brings: None,
            program: self.program_id,
            max_gives: None,
            for_signers: None,
        }
    }

    fn ask_by(&mut self, signers: Vec<Id>, wish: Wish, shown: &[ShownPart]) -> String {
        let once = signers[0];
        let ask = self.ask_wish(&wish, vec![]);
        self.submit(once, signers, vec![], vec![], vec![ask], shown)
    }

    fn patch_row<T: Cbor>(&mut self, key: &[u8], value: &T) {
        self.ledger.is.state.book.insert((Topic::State(self.at), Table::State, key.to_vec()), encode(value));
    }

    fn get_row<T: Cbor>(&self, key: &[u8]) -> Option<T> {
        self.ledger.row(Topic::State(self.at), Table::State, key).map(|b| decode(b).unwrap())
    }
    fn has_row(&self, key: &[u8]) -> bool {
        self.ledger.row(Topic::State(self.at), Table::State, key).is_some()
    }
    fn place(&self, id: u32) -> Place {
        self.get_row(&place_key(id)).unwrap()
    }
    fn tree(&self) -> TreeState {
        self.get_row(TREE_KEY).unwrap()
    }
    fn money(&self) -> MoneyState {
        self.get_row(MONEY_KEY).unwrap()
    }
    fn cfg(&self) -> Config {
        self.get_row(CONFIG_KEY).unwrap()
    }
    fn bal(&self, owner: Id) -> u128 {
        self.ledger.has(owner, self.asset)
    }

    /// Compute the exact admission fee for vouching under `voucher` right now (None if too deep).
    fn quote_fee(&self, voucher: u32) -> Option<u128> {
        let cfg = self.cfg();
        let tree = self.tree();
        let mut ancs = Vec::new();
        let mut cur = Some(voucher);
        while let Some(id) = cur {
            let p = self.place(id);
            ancs.push(Ancestor { depth: p.depth as u8, size: p.size });
            cur = p.voucher;
        }
        let v = self.place(voucher);
        let e = excess((v.depth + 1) as u8, tree.x, &tree.means, &ancs, v.open);
        price(cfg.base.low(), e)
    }

    fn found(&mut self, who: Id, key: Id) -> String {
        self.ask_by(vec![who, key], Wish::Found { who }, &[])
    }

    fn admit(&mut self, voucher: u32, n: u32, pays_override: Option<u128>) -> String {
        let v = self.place(voucher);
        let Some(fee) = self.quote_fee(voucher) else {
            let wish = Wish::Admit {
                pays: Amount::from_u128(pays_override.unwrap_or(u128::MAX)),
                key: person_key(n),
                who: person_who(n),
                voucher,
                card: person_card(n),
            };
            return self.submit(
                v.who,
                vec![v.who, person_who(n), person_key(n)],
                vec![],
                vec![],
                vec![self.ask_wish(&wish, vec![])],
                &[],
            );
        };
        let pays = pays_override.unwrap_or(3 * fee);
        let wish = Wish::Admit {
            pays: Amount::from_u128(pays),
            key: person_key(n),
            who: person_who(n),
            voucher,
            card: person_card(n),
        };
        let gives = if pays > 0 {
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(pays) }]
        } else {
            vec![]
        };
        let from = if pays > 0 { vec![free(v.who, self.asset)] } else { vec![] };
        self.submit(
            v.who,
            vec![v.who, person_who(n), person_key(n)],
            from,
            gives,
            vec![self.ask_wish(&wish, vec![])],
            &[],
        )
    }

    fn turn(&mut self) -> String {
        self.ask_by(vec![person_who(0)], Wish::Turn {}, &[])
    }

    fn settle(&mut self, place: u32) -> String {
        let p = self.place(place);
        let mut from = vec![];
        let mut pays = vec![];
        if let Some(pid) = p.guard.or(p.voucher) {
            let poster = self.place(pid);
            from.push(free(self.at, self.asset));
            pays.push(Pays { of: self.asset, to: poster.who });
        }
        self.submit(
            person_who(0),
            vec![person_who(0)],
            from,
            vec![],
            vec![self.ask_wish(&Wish::Settle { place }, pays)],
            &[],
        )
    }

    fn leave(&mut self, place: u32, signer: Id) -> String {
        self.ask_by(vec![signer], Wish::Leave { place }, &[])
    }

    fn return_place(&mut self, place: u32) -> String {
        let p = self.place(place);
        self.ask_by(vec![p.who, p.key], Wish::Return { place }, &[])
    }

    fn mark(&mut self, place: u32) -> String {
        self.ask_by(vec![person_who(0)], Wish::Mark { place }, &[])
    }

    fn adopt(&mut self, place: u32, guard: u32, pays_override: Option<u128>) -> String {
        let p = self.place(place);
        let g = self.place(guard);
        let pays = pays_override.unwrap_or(2 * self.cfg().base.low());
        let gives = if pays > 0 {
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(pays) }]
        } else {
            vec![]
        };
        let from = if pays > 0 { vec![free(g.who, self.asset)] } else { vec![] };
        self.submit(
            g.who,
            vec![g.who, p.who],
            from,
            gives,
            vec![self.ask_wish(&Wish::Adopt { pays: Amount::from_u128(pays), guard, place }, vec![])],
            &[],
        )
    }

    fn fund_with(&mut self, payer: Id, amount: u128, concurrent_payment: u128) -> String {
        let mut from = vec![free(self.at, self.asset)];
        let mut gives = vec![];
        if concurrent_payment > 0 {
            from.push(free(payer, self.asset));
            gives.push(Give {
                to: To::Account { owner: self.at },
                from: 1,
                owed: false,
                amount: Amount::from_u128(concurrent_payment),
            });
        }
        self.submit(
            payer,
            vec![payer],
            from,
            gives,
            vec![self.ask_wish(&Wish::Fund { amount: Amount::from_u128(amount) }, vec![])],
            &[],
        )
    }

    fn spill(&mut self) -> String {
        let cfg = self.cfg();
        let (from, pays) = match cfg.sink {
            Sink::Account { owner } => (
                vec![free(self.at, self.asset)],
                vec![Pays { of: self.asset, to: owner }],
            ),
            Sink::Destroy {} => (
                vec![free(self.at, self.asset), Source::Supply { unit: None, resource_id: self.asset }],
                vec![],
            ),
        };
        self.submit(
            person_who(0),
            vec![person_who(0)],
            from,
            vec![],
            vec![self.ask_wish(&Wish::Spill {}, pays)],
            &[],
        )
    }

    fn challenge_named(&mut self, place: u32, ground: Ground, by_place: u32, payer: Id, pays: u128) -> (String, Id) {
        let ch_who = self.place(by_place).who;
        let wish = Wish::Challenge {
            pays: Amount::from_u128(pays),
            text: sha256(b"evidence text"),
            payer,
            place,
            ground,
            by: Challenger::Named { place: by_place },
        };
        let (code, tx) = self.submit_with_tx(
            payer,
            vec![payer, ch_who],
            vec![free(payer, self.asset)],
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(pays) }],
            vec![self.ask_wish(&wish, vec![])],
            &[],
        );
        (code, challenge_case_id(&tx, place))
    }

    fn appeal(
        &mut self,
        case: Id,
        payer: Id,
        pays: u128,
        first: &ShownFirstDecision,
        judge: &Judge,
        through_ms: Option<u64>,
    ) -> String {
        let shown = [show_first(judge, case, first, through_ms)];
        self.submit(
            payer,
            vec![payer],
            vec![free(payer, self.asset)],
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(pays) }],
            vec![self.ask_wish(&Wish::Appeal { pays: Amount::from_u128(pays), case }, vec![])],
            &shown,
        )
    }

    fn apply_verdict(&mut self, case: Id, v: &ShownVerdict, judge: &Judge, through_ms: Option<u64>, payees: Vec<Id>) -> String {
        let shown = [show_verdict(judge, case, v, through_ms)];
        let from = if payees.is_empty() { vec![] } else { vec![free(self.at, self.asset)] };
        let pays = payees.into_iter().map(|to| Pays { of: self.asset, to }).collect();
        self.submit(
            person_who(0),
            vec![person_who(0)],
            from,
            vec![],
            vec![self.ask_wish(&Wish::Verdict { case }, pays)],
            &shown,
        )
    }

    fn decide_case(&mut self, case: Id, place: u32, outcome: VerdictOutcome, voucher: VoucherTag, payees: Vec<Id>) -> String {
        let rec: CaseRecord = self.get_row(&case_key(&case)).unwrap();
        let now = self.ledger.now;
        let v = ShownVerdict {
            card: None,
            place,
            round: 1,
            ground: rec.ground,
            new_key: None,
            new_who: None,
            final_ms: now,
            outcome,
            voucher,
            frivolous: false,
        };
        self.apply_verdict(case, &v, &gov_judge(), Some(now), payees)
    }

    fn decide_gov(&mut self, n: u32, d: &ShownDecision, judge: &Judge, through_ms: Option<u64>) -> String {
        let shown = [show_decision(judge, n, d, through_ms)];
        self.ask_by(vec![person_who(0)], Wish::Decide { n }, &shown)
    }

    fn seat_judge(&mut self, judge: &Judge, through_ms: Option<u64>) -> String {
        let shown = [show_accepts(judge, self.at, through_ms)];
        self.ask_by(vec![person_who(0)], Wish::SeatJudge {}, &shown)
    }
}

#[test]
fn opening_found_and_refusals() {
    // 1. Opening only writes founder offers and `judge_offer`; 0 places until founders sign `found`!
    let mut h = Harness::new_unclaimed(None, 1);
    assert_eq!(h.tree().places, 0);
    assert_eq!(h.tree().next_branches, 0);
    assert_eq!(h.cfg().judge, None);
    assert_eq!(h.get_row::<Judge>(JUDGE_OFFER_KEY), Some(gov_judge()));
    for i in 0..7u32 {
        let offer: FounderOffer = h.get_row(&founder_key(&person_who(i))).unwrap();
        assert_eq!(offer.key, person_key(i));
        assert!(offer.opening);
        assert_eq!(offer.until_epoch, 2);
    }

    // `found` refusals: not named, missing `who`, missing `key`
    assert_eq!(h.found(person_who(99), person_key(99)), no(NOT_FOUND));
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Found { who: person_who(0) }, &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_key(0)], Wish::Found { who: person_who(0) }, &[]), no(NOT_ALLOWED));

    // Claim 6 founders: `admit` MUST be refused until 7 founders have taken their places!
    for i in 0..6u32 {
        assert_eq!(h.found(person_who(i), person_key(i)), "accepted");
    }
    assert_eq!(h.tree().next_branches, 6);
    assert_eq!(h.admit(0, 20, None), no(TOO_FEW_FOUNDERS));
    assert_eq!(h.bal(h.at), 0); // no money entered before 7 founders!

    // Claim 7th founder -> `admit` is STILL refused with `NO_JUDGE` until the opening judge answers!
    assert_eq!(h.found(person_who(6), person_key(6)), "accepted");
    assert_eq!(h.tree().places, 7);
    assert_eq!(h.tree().next_branches, 7);
    assert_eq!(h.tree().x, admission_rules::Q);
    for i in 0..7u32 {
        let p = h.place(i);
        assert_eq!(p.depth, 1);
        assert_eq!(p.branch, i as u16);
        assert_eq!(p.state, PlaceStatus::Live);
        assert_eq!(p.bond_state, BondStatus::Back);
        assert!(p.opening_founder);
        assert!(h.has_row(&set_admitted_key(&person_key(i))));
        assert!(h.has_row(&set_counted_key(&person_key(i))));
        assert!(h.has_row(&set_tenured_key(&person_key(i))));
        assert!(!h.has_row(&founder_key(&person_who(i))));
    }
    assert_eq!(h.admit(0, 20, None), no(NO_JUDGE));
    assert_eq!(h.bal(h.at), 0); // no money enters before the judge has answered!

    // Seat the opening judge via `seat_judge` -> now `admit` succeeds!
    let now = h.ledger.now;
    assert_eq!(h.seat_judge(&gov_judge(), Some(now)), "accepted");
    assert_eq!(h.cfg().judge, Some(gov_judge()));
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    assert_eq!(h.admit(0, 20, None), "accepted");

    // `found` too late (after 2 epochs) is refused with TOO_LATE!
    let mut h_late = Harness::new_unclaimed(None, 2);
    for i in 0..6u32 {
        assert_eq!(h_late.found(person_who(i), person_key(i)), "accepted");
    }
    h_late.set_epoch(1);
    // Epoch 1 is still within 2 epochs; advance to epoch 2 -> two epochs since opening are over!
    h_late.set_epoch(2);
    assert_eq!(h_late.found(person_who(6), person_key(6)), no(TOO_LATE));

    // Helper to attempt a bad opening.
    let try_open = |opening: Opening, salt: u8| -> String {
        let program = module("admission");
        let pid = sha256(&program);
        let mut l = Ledger::new(std::slice::from_ref(&program));
        let first_bytes: Bytes = encode(&opening).into();
        let salt_id = [salt; 32];
        let at = account_id(&First { salt: salt_id, input: first_bytes.clone(), program: pid });
        let a = Ask {
            at,
            fuel: ASK_FUEL,
            pays: vec![],
            first: Some(Begins { salt: salt_id, input: first_bytes }),
            input: None,
            reads: vec![],
            brings: None,
            program: pid,
            max_gives: None,
            for_signers: None,
        };
        l.code(ALICE, Deal { asks: vec![a], ..deal(ALICE, 1) })
    };

    let base_open = || default_opening(gold(), gov_judge());

    let mut freezable_def = defined(99, who(0), MintedBy::Nobody);
    freezable_def.freezer = Some(who(0));
    assert!(book::ids::can_freeze(&freezable_def.id()));
    let mut o = base_open();
    o.asset = freezable_def.id();
    assert_eq!(try_open(o, 3), no(CAN_BE_FROZEN));

    let mut o = base_open();
    o.founders = founders(6);
    assert_eq!(try_open(o, 4), no(contract::MALFORMED));

    let mut o = base_open();
    o.founders[1].key = o.founders[0].key;
    assert_eq!(try_open(o, 5), no(contract::MALFORMED));

    let mut o = base_open();
    o.base = Amount::ZERO;
    assert_eq!(try_open(o, 6), no(contract::MALFORMED));

    let mut o = base_open();
    o.base = Amount::from_u128(MAX_BASE + 1);
    assert_eq!(try_open(o, 7), no(contract::MALFORMED));

    let mut o = base_open();
    o.judge.of = ShownFrom::None {};
    assert_eq!(try_open(o, 8), no(contract::MALFORMED));

    let mut o = base_open();
    o.zk.as_mut().unwrap().counted_cohort_mask = 0b110;
    assert_eq!(try_open(o, 9), no(contract::MALFORMED));
}

#[test]
fn admit_pays_surplus_spill_fund_and_recoup() {
    let opening = Opening {
        zk: None,
        // 6*10 + 32*10 = 380 <= pool_most (500)
        pay: PayCaps { inspector: Amount::of(10), juror: Amount::of(10), random: Amount::of(10) },
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(500),
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut h = Harness::new(Some(opening), 10);

    // 1. Missing newcomer `who` or `key` signature -> NOT_ALLOWED
    let wish7 = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(7),
        who: person_who(7),
        voucher: 0,
        card: person_card(7),
    };
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0), person_key(7)],
            vec![free(person_who(0), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
            vec![h.ask_wish(&wish7, vec![])],
            &[],
        ),
        no(NOT_ALLOWED)
    );
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0), person_who(7)],
            vec![free(person_who(0), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
            vec![h.ask_wish(&wish7, vec![])],
            &[],
        ),
        no(NOT_ALLOWED)
    );

    // 2. `pays` one unit too low (3 * BASE - 1) -> PAYS_TOO_LOW
    assert_eq!(h.admit(0, 7, Some(3 * BASE - 1)), no(PAYS_TOO_LOW));

    // 3. Signer gives to the contract exceed `pays` -> OVERPAID!
    let code = h.submit(
        person_who(0),
        vec![person_who(0), person_who(7), person_key(7)],
        vec![free(person_who(0), h.asset)],
        vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE + 1) }],
        vec![h.ask_wish(&wish7, vec![])],
        &[],
    );
    assert_eq!(code, no(OVERPAID));

    // 4. Atomic recoup deal where admission is REFUSED (`pays` 1 unit too low): NOBODY pays anybody!
    let v_before = h.bal(person_who(0));
    let n_before = h.bal(person_who(7));
    let c_before = h.bal(h.at);
    let bad_recoup = Wish::Admit {
        pays: Amount::from_u128(3 * BASE - 1),
        key: person_key(7),
        who: person_who(7),
        voucher: 0,
        card: person_card(7),
    };
    let code = h.submit(
        person_who(0),
        vec![person_who(0), person_who(7), person_key(7)],
        vec![free(person_who(0), h.asset), free(person_who(7), h.asset)],
        vec![
            Give { to: To::Account { owner: person_who(0) }, from: 1, owed: false, amount: Amount::from_u128(BASE) },
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE - 1) },
        ],
        vec![h.ask_wish(&bad_recoup, vec![])],
        &[],
    );
    assert_eq!(code, no(PAYS_TOO_LOW));
    assert_eq!((h.bal(person_who(0)), h.bal(person_who(7)), h.bal(h.at)), (v_before, n_before, c_before));

    // 5. Valid atomic recoup deal: ALL of `pays` goes to contract (fee=1000 into pool, bond=2000 into bonds)!
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0), person_who(7), person_key(7)],
            vec![free(person_who(0), h.asset), free(person_who(7), h.asset)],
            vec![
                Give { to: To::Account { owner: person_who(0) }, from: 1, owed: false, amount: Amount::from_u128(BASE) },
                Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) },
            ],
            vec![h.ask_wish(&wish7, vec![])],
            &[],
        ),
        "accepted"
    );
    assert_eq!(h.bal(person_who(7)), n_before - BASE);
    assert_eq!(h.bal(person_who(0)), v_before - 3 * BASE + BASE);
    assert_eq!(h.bal(h.at), 3 * BASE);
    assert_eq!(h.money().pool.low(), BASE); // pool = 1000 > pool_most (500)
    assert_eq!(h.money().bonds.low(), 2 * BASE);
    assert_eq!(h.bal(sink_owner()), 0);
    assert!(h.has_row(&kid_key(0, 7)));

    // 6. `spill` sends the surplus above `pool_most` (500) to `sink`, and refuses once at `pool_most`!
    assert_eq!(h.spill(), "accepted");
    assert_eq!(h.bal(sink_owner()), 500);
    assert_eq!(h.money().pool.low(), 500);
    assert_eq!(h.spill(), no(NOTHING_TO_DO));

    // 7. `pays` too high by any amount (e.g. 3*BASE + 7_500): surplus is added to the bond and comes back in full!
    let surplus: u128 = 7_500;
    assert_eq!(h.admit(1, 8, Some(3 * BASE + surplus)), "accepted");
    assert_eq!(h.place(8).fee.low(), BASE);
    assert_eq!(h.place(8).bond.low(), 2 * BASE + surplus);
    h.set_epoch(13);
    let b1_before = h.bal(person_who(1));
    assert_eq!(h.settle(8), "accepted");
    assert_eq!(h.bal(person_who(1)), b1_before + 2 * BASE + surplus);
    assert_eq!(h.place(8).bond_state, BondStatus::Back);

    // 8. Money that an account program (`obedient`) overpaid beyond `pays` is captured by `fund`!
    let ob_salt = [12u8; 32];
    let ob_first = says(&Word { gives: vec![], keeps: vec![], wants: vec![], agrees: Agrees::No {}, relies: vec![] });
    let ob_id = account_id(&First { salt: ob_salt, input: ob_first.clone(), program: h.obedient_id });
    h.fund_account(ob_id, 50_000);
    let ob_begin = Ask {
        at: ob_id,
        fuel: 2_000,
        pays: vec![],
        first: Some(Begins { salt: ob_salt, input: ob_first }),
        input: None,
        reads: vec![],
        brings: None,
        program: h.obedient_id,
        max_gives: None,
        for_signers: None,
    };
    assert_eq!(h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![ob_begin], &[]), "accepted");

    // In one deal: `ob_id` gives 3*BASE + 777 to `admission`, while `admit` names `pays = 3*BASE`!
    let extra: u128 = 777;
    let ob_word = Word {
        gives: vec![Give {
            to: To::Account { owner: h.at },
            from: 0,
            owed: false,
            amount: Amount::from_u128(3 * BASE + extra),
        }],
        keeps: vec![],
        wants: vec![],
        agrees: Agrees::No {},
        relies: vec![],
    };
    let ob_ask = Ask {
        at: ob_id,
        fuel: 2_000,
        pays: vec![Pays { of: h.asset, to: h.at }],
        first: None,
        input: Some(says(&ob_word)),
        reads: vec![],
        brings: None,
        program: h.obedient_id,
        max_gives: None,
        for_signers: None,
    };
    let admit9 = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(9),
        who: person_who(9),
        voucher: 2,
        card: person_card(9),
    };
    assert_eq!(
        h.submit(
            person_who(2),
            vec![person_who(2), person_who(9), person_key(9)],
            vec![free(ob_id, h.asset)],
            vec![],
            vec![ob_ask, h.ask_wish(&admit9, vec![])],
            &[],
        ),
        "accepted"
    );
    assert_eq!(h.bal(h.at), h.money().total().unwrap() + extra);
    // Asking `fund` for 1 unit more than uncounted balance fails with `deal:not_kept`!
    assert_eq!(h.fund_with(person_who(0), extra + 1, 0), "deal:not_kept");
    // Asking `fund` for exact uncounted `extra` (with NO new payment) absorbs it into `pool`!
    let pool_before = h.money().pool.low();
    assert_eq!(h.fund_with(person_who(0), extra, 0), "accepted");
    assert_eq!(h.money().pool.low(), pool_before + extra);
    assert_eq!(h.bal(h.at), h.money().total().unwrap());

    // `fund` counts what stays in the account, and an admission counts what it brings. Both in one deal
    // would count the same money twice, so this rests on the book asking a contract only once a deal.
    let admit12 = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(12),
        who: person_who(12),
        voucher: 2,
        card: person_card(12),
    };
    let fund = Wish::Fund { amount: Amount::from_u128(3 * BASE) };
    let (held, fund_ask, admit_ask) = (h.money(), h.ask_wish(&fund, vec![]), h.ask_wish(&admit12, vec![]));
    for asks in [vec![fund_ask.clone(), admit_ask.clone()], vec![admit_ask, fund_ask]] {
        assert_eq!(
            h.submit(
                person_who(2),
                vec![person_who(2), person_who(12), person_key(12)],
                vec![free(person_who(2), h.asset), free(h.at, h.asset)],
                vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
                asks,
                &[],
            ),
            "ask:malformed"
        );
    }
    assert_eq!(h.money(), held);

    // 9. Duplicate `key` or `who` -> KEY_TAKEN / WHO_TAKEN
    let dup_key = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(7),
        who: person_who(10),
        voucher: 1,
        card: person_card(10),
    };
    assert_eq!(
        h.submit(
            person_who(1),
            vec![person_who(1), person_who(10), person_key(7)],
            vec![free(person_who(1), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
            vec![h.ask_wish(&dup_key, vec![])],
            &[],
        ),
        no(KEY_TAKEN)
    );
    let dup_who = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(10),
        who: person_who(7),
        voucher: 1,
        card: person_card(10),
    };
    assert_eq!(
        h.submit(
            person_who(1),
            vec![person_who(1), person_who(7), person_key(10)],
            vec![free(person_who(1), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
            vec![h.ask_wish(&dup_who, vec![])],
            &[],
        ),
        no(WHO_TAKEN)
    );

    // 10. Unseasoned newcomer 9 cannot vouch at epochs 13 & 14; succeeds at epoch 15!
    assert_eq!(h.admit(9, 11, None), no(CANNOT_VOUCH));
    h.set_epoch(14);
    assert_eq!(h.admit(9, 11, None), no(CANNOT_VOUCH));
    h.set_epoch(15);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(9, 11, None), "accepted");

    // 11. `spill` with `Sink::Destroy` burns surplus directly to supply!
    let burn_opening = Opening {
        zk: None,
        // 6*0 + 32*0 = 0 <= pool_most (0)
        pay: PayCaps { inspector: Amount::ZERO, juror: Amount::ZERO, random: Amount::ZERO },
        base: Amount::from_u128(BASE),
        sink: Sink::Destroy {},
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::ZERO,
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut hb = Harness::new(Some(burn_opening), 11);
    assert_eq!(hb.admit(0, 7, None), "accepted");
    assert_eq!(hb.money().pool.low(), BASE);
    assert_eq!(hb.bal(hb.at), 3 * BASE);
    assert_eq!(hb.spill(), "accepted");
    assert_eq!(hb.money().pool.low(), 0);
    assert_eq!(hb.money().bonds.low(), 2 * BASE);
    assert_eq!(hb.bal(hb.at), 2 * BASE);
}

#[test]
fn turn_and_too_deep_chain() {
    // Turn works cleanly even before any founder has claimed (`branches == 0`)!
    let mut h0 = Harness::new_unclaimed(None, 19);
    h0.set_epoch(1);
    assert_eq!(h0.turn(), "accepted");
    assert_eq!(h0.tree().epoch, 1);

    let mut h = Harness::new(None, 20);
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));
    h.set_time(h.begun_ms - 1);
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));
    h.set_epoch(1);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.tree().epoch, 1);
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));

    let mut parent = 0u32;
    let mut next_person = 7u32;
    let mut cur_epoch = 1u32;
    let mut hit_too_deep = false;
    for _ in 0..12 {
        let v = h.place(parent);
        let ancs = {
            let mut a = Vec::new();
            let mut c = Some(parent);
            while let Some(id) = c {
                let p = h.place(id);
                a.push(Ancestor { depth: p.depth as u8, size: p.size });
                c = p.voucher;
            }
            a
        };
        let e = excess((v.depth + 1) as u8, h.tree().x, &h.tree().means, &ancs, v.open);
        if price(h.cfg().base.low(), e).is_none() {
            let wish = Wish::Admit {
                pays: Amount::from_u128(u128::MAX),
                key: person_key(next_person),
                who: person_who(next_person),
                voucher: parent,
                card: person_card(next_person),
            };
            let code = h.submit(
                v.who,
                vec![v.who, person_who(next_person), person_key(next_person)],
                vec![],
                vec![],
                vec![h.ask_wish(&wish, vec![])],
                &[],
            );
            assert_eq!(code, no(TOO_DEEP));
            hit_too_deep = true;
            break;
        }
        let fee = price(h.cfg().base.low(), e).unwrap();
        h.fund_account(v.who, fee * 4 + 1_000_000);
        assert_eq!(h.admit(parent, next_person, Some(3 * fee)), "accepted");
        parent = next_person;
        next_person += 1;
        cur_epoch += 2;
        h.set_epoch(cur_epoch);
        assert_eq!(h.turn(), "accepted");
    }
    assert!(hit_too_deep, "bare chain must hit too_deep refusal");
}

#[test]
fn settle_and_every_bond_release_refusal() {
    let mut h = Harness::new(None, 30);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));

    h.set_epoch(1);
    assert_eq!(h.settle(7), "accepted");
    assert!(h.has_row(&set_counted_key(&person_key(7))));
    assert!(!h.has_row(&set_tenured_key(&person_key(7))));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));

    // A moment (1 ms) before epoch 13: bond NOT released
    h.set_time(h.begun_ms + 13 * EPOCH_MS - 1);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // Open case blocks bond release at epoch 13
    let (code, case_id) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    h.set_epoch(13);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // Verdict `silent` starts silence at epoch 13: bond STILL NOT released during silence!
    assert_eq!(h.decide_case(case_id, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Dormant);
    assert_eq!(h.place(7).silent_since, Some(13));
    assert!(!h.has_row(&set_counted_key(&person_key(7))));

    h.set_epoch(20);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // Epoch 26 (13 epochs of silence): lapses & forfeits bond to pool
    h.set_epoch(26);
    let pool_before = h.money().pool.low();
    let v_bal_before = h.bal(person_who(0));
    assert_eq!(h.settle(7), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Lapsed);
    assert_eq!(h.place(7).bond_state, BondStatus::Slashed);
    assert_eq!(h.place(7).silent_since, None);
    assert_eq!(h.place(0).open, 0);
    assert_eq!(h.place(0).size, 1);
    assert_eq!(h.money().pool.low(), pool_before + 2 * BASE);
    assert_eq!(h.bal(person_who(0)), v_bal_before);

    // Lapsed answers -> Live again, re-enters filling, no new bond, tenured immediately by age (§3.3.1 rule 2)
    let (code, case_ans) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(case_ans, 7, VerdictOutcome::Answered, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Live);
    assert_eq!(h.place(7).bond_state, BondStatus::Slashed);
    assert_eq!(h.place(0).open, 0);
    assert_eq!(h.place(0).size, 2);
    assert!(h.has_row(&set_counted_key(&person_key(7))));
    assert!(h.has_row(&set_tenured_key(&person_key(7))));

    // Normal bond release -> released ONCE, second settle -> NOTHING_TO_DO
    assert_eq!(h.admit(1, 8, None), "accepted");
    h.set_epoch(39);
    let b1_before = h.bal(person_who(1));
    assert_eq!(h.settle(8), "accepted");
    assert_eq!(h.place(8).bond_state, BondStatus::Back);
    assert_eq!(h.place(1).open, 0);
    assert_eq!(h.bal(person_who(1)), b1_before + 2 * BASE);
    assert!(h.has_row(&set_tenured_key(&person_key(8))));
    assert_eq!(h.settle(8), no(NOTHING_TO_DO));

    // Bond NOT released 13 epochs after admission when adopted later; released 13 epochs after adoption (with surplus)!
    h.set_epoch(40);
    assert_eq!(h.admit(2, 9, None), "accepted");
    h.set_epoch(42);
    assert_eq!(h.admit(9, 10, None), "accepted");
    let (code, c9) = h.challenge_named(9, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c9, 9, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");

    h.set_epoch(47);
    assert_eq!(h.adopt(10, 3, Some(2 * BASE - 1)), no(PAYS_TOO_LOW));
    let adopt_pays = 2 * BASE + 900;
    assert_eq!(h.adopt(10, 3, Some(adopt_pays)), "accepted");
    assert_eq!(h.place(10).bond_epoch, 47);
    assert_eq!(h.place(10).bond.low(), adopt_pays);
    assert_eq!(h.place(10).guard, Some(3));
    assert_eq!(h.place(3).open, 1);
    assert_eq!(h.place(9).open, 0);

    // Epoch 55 (13 after admission 42, only 8 after adoption 47): NOT releasable
    h.set_epoch(55);
    assert_eq!(h.settle(10), no(NOTHING_TO_DO));
    assert_eq!(h.place(10).bond_state, BondStatus::Held);
    // Epoch 60 (13 after adoption 47): full `adopt_pays` returns to guard 3!
    h.set_epoch(60);
    let b3_before = h.bal(person_who(3));
    assert_eq!(h.settle(10), "accepted");
    assert_eq!(h.place(10).bond_state, BondStatus::Back);
    assert_eq!(h.place(3).open, 0);
    assert_eq!(h.bal(person_who(3)), b3_before + adopt_pays);
}

#[test]
fn settle_slashing_complicit_voucher_bond_rule_7() {
    let mut h = Harness::new(None, 31);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    let bond8 = h.place(8).bond.low();

    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let pool_before = h.money().pool.low();
    assert_eq!(h.decide_case(c8, 8, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(1)]), "accepted");
    assert!(h.place(7).complicit);
    assert_eq!(h.place(7).bond.low(), BASE);
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.place(0).open, 1);
    assert_eq!(h.money().pool.low(), pool_before + (bond8 - bond8 / 2) + BASE);

    h.set_epoch(15);
    let b7_before = h.bal(person_who(7));
    let pool_before = h.money().pool.low();
    assert_eq!(h.settle(9), "accepted");
    assert_eq!(h.bal(person_who(7)), b7_before);
    assert_eq!(h.place(9).bond_state, BondStatus::Slashed);
    assert!(h.place(9).orphan);
    assert_eq!(h.place(7).open, 0);
    assert_eq!(h.money().pool.low(), pool_before + h.place(9).bond.low());
}

#[test]
fn leave_return_lapsed_rekey_and_one_place_for_life() {
    let mut h = Harness::new(None, 40);
    assert_eq!(h.admit(0, 7, None), "accepted"); // place 7, epoch 0
    h.set_epoch(1);
    assert_eq!(h.settle(7), "accepted");

    // Wrong signer cannot leave; open case & dormant block leave
    assert_eq!(h.leave(7, person_who(1)), no(NOT_ALLOWED));
    let (code, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));
    assert_eq!(h.decide_case(c7, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Dormant);
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));

    // Answer back to Live, then leave cleanly at epoch 1
    let (code, c7b) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c7b, 7, VerdictOutcome::Answered, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.leave(7, person_who(7)), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Left);
    assert_eq!(h.place(7).left_epoch, Some(1));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.place(0).open, 1);
    assert_eq!(h.place(0).size, 1);
    // Law 3: `who` and `key` stay bound to place 7 even while Left!
    assert_eq!(h.get_row::<u32>(&who_key(&person_who(7))), Some(7));
    assert_eq!(h.get_row::<u32>(&key_key(&person_key(7))), Some(7));
    assert!(!h.has_row(&set_admitted_key(&person_key(7))));
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));

    // Re-admitting the SAME `who` or `key` after leaving is REFUSED!
    assert_eq!(h.admit(1, 7, None), no(WHO_TAKEN));
    let dup_key = Wish::Admit {
        pays: Amount::from_u128(3 * BASE),
        key: person_key(7),
        who: person_who(90),
        voucher: 1,
        card: person_card(90),
    };
    assert_eq!(
        h.submit(
            person_who(1),
            vec![person_who(1), person_who(90), person_key(7)],
            vec![free(person_who(1), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
            vec![h.ask_wish(&dup_key, vec![])],
            &[],
        ),
        no(KEY_TAKEN)
    );

    // `return` refusals: missing `key`, missing `who`, open case, silent_since set
    assert_eq!(h.ask_by(vec![person_who(7)], Wish::Return { place: 7 }, &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_key(7)], Wish::Return { place: 7 }, &[]), no(NOT_ALLOWED));
    let (code, c_left) = h.challenge_named(7, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.return_place(7), no(CANNOT_RETURN));
    assert_eq!(h.decide_case(c_left, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(7).silent_since, Some(1));
    assert_eq!(h.return_place(7), no(CANNOT_RETURN)); // blocked while silent_since is set!

    // `stays` on Left clears `silent_since` and keeps place Left!
    let (code, c_left2) = h.challenge_named(7, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c_left2, 7, VerdictOutcome::Stays, VoucherTag::None, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Left);
    assert_eq!(h.place(7).silent_since, None);

    // Valid `return` at epoch 6 (`away = 6 - 1 = 5`): age & held bond_epoch move on by 5, counted from epoch 7!
    h.set_epoch(6);
    assert_eq!(h.return_place(7), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Live);
    assert_eq!(h.place(7).left_epoch, None);
    assert_eq!(h.place(7).epoch, 5); // 0 + 5
    assert_eq!(h.place(7).bond_epoch, 5); // 0 + 5
    assert_eq!(h.place(7).barred_until, 7); // 6 + 1
    assert_eq!(h.place(7).penalized_until, 7); // 6 + 1
    assert_eq!(h.place(0).size, 2);
    assert!(h.has_row(&set_admitted_key(&person_key(7))));
    assert!(!h.has_row(&set_counted_key(&person_key(7))));
    assert_eq!(h.admit(7, 50, None), no(CANNOT_VOUCH));
    // Bond does NOT mature at epoch 13 (old epoch 0 + 13), only at epoch 18 (5 + 13)!
    h.set_epoch(13);
    assert_eq!(h.settle(7), "accepted"); // enters `counted` only, bond still held!
    assert!(h.has_row(&set_counted_key(&person_key(7))));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    h.set_epoch(18);
    assert_eq!(h.settle(7), "accepted");
    assert_eq!(h.place(7).bond_state, BondStatus::Back);

    // A complicit voucher who leaves and returns STILL cannot vouch (Law 7), and may leave again in the same epoch!
    assert_eq!(h.admit(1, 20, None), "accepted"); // place 8 at epoch 18
    h.set_epoch(20);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(8, 21, None), "accepted"); // place 9 under place 8
    let (code, c9) = h.challenge_named(9, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c9, 9, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(2)]), "accepted");
    assert!(h.place(8).complicit);
    assert_eq!(h.place(8).barred_until, BARRED_FOREVER);
    // Struck place 9's `who` and `key` stay bound -> cannot be admitted again!
    assert_eq!(h.admit(2, 21, None), no(WHO_TAKEN));
    assert_eq!(h.leave(8, person_who(20)), "accepted");
    h.set_epoch(22);
    assert_eq!(h.return_place(8), "accepted");
    assert!(h.place(8).complicit);
    assert_eq!(h.place(8).barred_until, BARRED_FOREVER);
    assert_eq!(h.leave(8, person_who(20)), "accepted");
    h.set_epoch(24);
    assert_eq!(h.return_place(8), "accepted");
    h.set_epoch(40);
    assert_eq!(h.admit(8, 22, None), no(CANNOT_VOUCH));

    // Left while bond held -> bond paid back at maturity -> becomes `Lapsed`, `return` REFUSED!
    assert_eq!(h.admit(3, 25, None), "accepted"); // place 10 at epoch 40
    assert_eq!(h.leave(10, person_who(25)), "accepted");
    assert_eq!(h.place(10).state, PlaceStatus::Left);
    h.set_epoch(53);
    let b3_before = h.bal(person_who(3));
    assert_eq!(h.settle(10), "accepted");
    assert_eq!(h.bal(person_who(3)), b3_before + 2 * BASE);
    assert_eq!(h.place(10).bond_state, BondStatus::Back);
    assert_eq!(h.place(10).state, PlaceStatus::Lapsed);
    assert_eq!(h.return_place(10), no(CANNOT_RETURN));
    // Re-admitting `who` of a Lapsed place is REFUSED!
    assert_eq!(h.admit(3, 25, None), no(WHO_TAKEN));

    // Lapsed (from silence) -> `leave` drops `admitted`, stays `Lapsed`, `return` REFUSED!
    assert_eq!(h.admit(4, 26, None), "accepted"); // place 11 at epoch 53
    let (code, c11) = h.challenge_named(11, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c11, 11, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(2)]), "accepted");
    h.set_epoch(66);
    assert_eq!(h.settle(11), "accepted");
    assert_eq!(h.place(11).state, PlaceStatus::Lapsed);
    assert!(h.has_row(&set_admitted_key(&person_key(26))));
    assert_eq!(h.leave(11, person_who(26)), "accepted");
    assert!(!h.has_row(&set_admitted_key(&person_key(26))));
    assert_eq!(h.place(11).state, PlaceStatus::Lapsed);
    assert_eq!(h.return_place(11), no(CANNOT_RETURN));
    // Second `leave` on already-dropped Lapsed place -> NOTHING_TO_DO
    assert_eq!(h.leave(11, person_who(26)), no(NOTHING_TO_DO));

    // Left -> `answered` brings it back to Live at once!
    assert_eq!(h.admit(5, 27, None), "accepted"); // place 12 at epoch 66
    assert_eq!(h.leave(12, person_who(27)), "accepted");
    let (code, c12) = h.challenge_named(12, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c12, 12, VerdictOutcome::Answered, VoucherTag::None, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(12).state, PlaceStatus::Live);
    assert_eq!(h.place(12).left_epoch, None);
    assert!(h.has_row(&set_admitted_key(&person_key(27))));

    // Left -> `rekey` brings it back to Live at once with new keys!
    assert_eq!(h.leave(12, person_who(27)), "accepted");
    let rk_case = id_of(41, 1);
    let now = h.ledger.now;
    let v_rk = ShownVerdict {
        card: None,
        place: 12,
        round: 1,
        ground: Ground::Nobody {},
        new_key: Some(person_key(127)),
        new_who: Some(person_who(127)),
        final_ms: now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let s_rk = [show_verdict(&h.judge, rk_case, &v_rk, Some(now))];
    assert_eq!(
        h.ask_by(
            vec![person_who(127), person_key(127)],
            Wish::Rekey { place: 12, case: rk_case, key: person_key(127), who: person_who(127) },
            &s_rk,
        ),
        "accepted"
    );
    assert_eq!(h.place(12).state, PlaceStatus::Live);
    assert_eq!(h.place(12).who, person_who(127));
    assert_eq!(h.get_row::<u32>(&who_key(&person_who(127))), Some(12));
    assert!(!h.has_row(&who_key(&person_who(27))));

    // Left -> silent -> 13 epochs -> `settle` forfeits bond and becomes `Lapsed`, `return` refused,
    // and challenge of a Left place with no held bond is refused!
    assert_eq!(h.admit(6, 28, None), "accepted"); // place 13 at epoch 66
    assert_eq!(h.leave(13, person_who(28)), "accepted");
    let (code, c13) = h.challenge_named(13, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c13, 13, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(2)]), "accepted");
    h.set_epoch(79);
    let pool_before = h.money().pool.low();
    assert_eq!(h.settle(13), "accepted");
    assert_eq!(h.place(13).state, PlaceStatus::Lapsed);
    assert_eq!(h.place(13).bond_state, BondStatus::Slashed);
    assert_eq!(h.money().pool.low(), pool_before + 2 * BASE);
    assert_eq!(h.return_place(13), no(CANNOT_RETURN));

    // `double` against a `Left` place AND against a `Struck` place (§3.3.1 rule 4, §4.1)!
    assert_eq!(h.admit(5, 29, None), "accepted"); // place 14 (will be Left)
    assert_eq!(h.leave(14, person_who(29)), "accepted");
    assert_eq!(h.admit(5, 30, None), "accepted"); // place 15 (double of Left place 14)
    assert_eq!(h.admit(5, 31, None), "accepted"); // place 16 (double of Struck place 9)
    let (code, cd_left) = h.challenge_named(15, Ground::Double { other: 14 }, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(cd_left, 15, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(15).state, PlaceStatus::Struck);
    assert_eq!(h.place(14).state, PlaceStatus::Left);
    assert_eq!(h.place(14).barred_until, 79 + 13);
    assert_eq!(h.place(14).penalized_until, 79 + 13);

    let (code, cd_struck) = h.challenge_named(16, Ground::Double { other: 9 }, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(cd_struck, 16, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(16).state, PlaceStatus::Struck);
    assert_eq!(h.place(9).state, PlaceStatus::Struck);

    // Rekeying a Struck place -> CANNOT_REKEY; re-admitting `key` of a Lapsed or Struck place -> KEY_TAKEN!
    let rk_struck_case = id_of(41, 2);
    let t_now = h.ledger.now;
    let v_rk_struck = ShownVerdict {
        card: None,
        place: 9,
        round: 1,
        ground: Ground::Nobody {},
        new_key: Some(person_key(128)),
        new_who: Some(person_who(128)),
        final_ms: t_now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    assert_eq!(
        h.ask_by(
            vec![person_who(128), person_key(128)],
            Wish::Rekey { place: 9, case: rk_struck_case, key: person_key(128), who: person_who(128) },
            &[show_verdict(&h.judge, rk_struck_case, &v_rk_struck, Some(t_now))],
        ),
        no(CANNOT_REKEY)
    );
    for (fresh_n, reused_key) in [(91u32, person_key(25)), (92u32, person_key(21))] {
        let wish_dup = Wish::Admit {
            pays: Amount::from_u128(3 * BASE),
            key: reused_key,
            who: person_who(fresh_n),
            voucher: 1,
            card: person_card(fresh_n),
        };
        assert_eq!(
            h.submit(
                person_who(1),
                vec![person_who(1), person_who(fresh_n), reused_key],
                vec![free(person_who(1), h.asset)],
                vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(3 * BASE) }],
                vec![h.ask_wish(&wish_dup, vec![])],
                &[],
            ),
            no(KEY_TAKEN)
        );
    }
}

#[test]
fn mark_adopt_and_orphan_confirmation() {
    let mut h = Harness::new(None, 50);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    assert_eq!(h.admit(7, 10, None), "accepted");
    assert_eq!(h.leave(10, person_who(10)), "accepted"); // place 10 is Left with held bond under place 7
    h.set_epoch(3);
    assert_eq!(h.settle(8), "accepted");
    assert_eq!(h.settle(9), "accepted");

    assert_eq!(h.mark(0), no(NOT_ORPHAN));
    assert_eq!(h.mark(8), no(NOT_ORPHAN));
    assert_eq!(h.adopt(8, 1, None), no(NOT_ORPHAN));

    let (code, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c7, 7, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");

    h.set_epoch(4);
    assert_eq!(h.admit(8, 20, None), no(CANNOT_VOUCH));

    // `mark(10)` on Left child with held bond slashes bond to pool AND moves place 10 to Lapsed (`return` refused)!
    assert_eq!(h.mark(10), "accepted");
    assert_eq!(h.place(10).bond_state, BondStatus::Slashed);
    assert_eq!(h.place(10).state, PlaceStatus::Lapsed);
    assert_eq!(h.return_place(10), no(CANNOT_RETURN));

    let pool_before = h.money().pool.low();
    let bond8 = h.place(8).bond.low();
    assert_eq!(h.mark(8), "accepted");
    assert!(h.place(8).orphan);
    assert_eq!(h.place(8).bond_state, BondStatus::Slashed);
    assert!(!h.has_row(&set_counted_key(&person_key(8))));
    assert_eq!(h.money().pool.low(), pool_before + bond8);
    assert_eq!(h.mark(8), no(NOTHING_TO_DO));

    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.decide_case(c8, 8, VerdictOutcome::Stays, VoucherTag::None, vec![person_who(2)]), "accepted");
    assert!(!h.place(8).orphan);
    assert!(h.place(8).confirmed);
    assert!(h.has_row(&set_counted_key(&person_key(8))));
    assert_eq!(h.mark(8), no(ALREADY_CONFIRMED));
    assert_eq!(h.adopt(8, 1, None), no(NOT_ORPHAN));

    // Overpaid signer gives on `adopt` -> OVERPAID; valid adopt -> accepted
    assert_eq!(h.adopt(9, 9, None), no(contract::MALFORMED));
    let over_adopt = Wish::Adopt { pays: Amount::from_u128(2 * BASE), guard: 1, place: 9 };
    assert_eq!(
        h.submit(
            person_who(1),
            vec![person_who(1), person_who(9)],
            vec![free(person_who(1), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2 * BASE + 1) }],
            vec![h.ask_wish(&over_adopt, vec![])],
            &[],
        ),
        no(OVERPAID)
    );
    assert_eq!(h.adopt(9, 1, None), "accepted");
    assert_eq!(h.place(9).guard, Some(1));
    assert!(!h.place(9).orphan);
    assert_eq!(h.mark(9), no(NOT_ORPHAN));
}

#[test]
fn verdicts_appeal_double_cooling_off_and_struck_account_still_pays() {
    let mut h = Harness::new(None, 60);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.admit(1, 8, None), "accepted");
    assert_eq!(h.admit(2, 9, None), "accepted");
    assert_eq!(h.admit(3, 10, None), "accepted");

    let (code, _) = h.challenge_named(8, Ground::Nobody {}, 7, person_who(7), 2 * BASE);
    assert_eq!(code, no(NOT_COUNTED));

    let (c1, cid1) = h.challenge_named(7, Ground::Name {}, 0, person_who(0), 2 * BASE);
    let (c2, cid2) = h.challenge_named(8, Ground::Taken {}, 0, person_who(0), 2 * BASE);
    let (c3, cid3) = h.challenge_named(9, Ground::Double { other: 7 }, 0, person_who(0), 2 * BASE);
    assert_eq!((c1.as_str(), c2.as_str(), c3.as_str()), ("accepted", "accepted", "accepted"));
    assert_eq!(h.challenge_named(10, Ground::Nobody {}, 0, person_who(0), 2 * BASE).0, no(TOO_MANY_CHALLENGES));

    // ---- Appeal refusals and valid appeal on cid1 ----
    let t_now = h.ledger.now;
    let first_stays = ShownFirstDecision {
        place: 7,
        outcome: VerdictOutcome::Stays,
        decided_ms: t_now,
        frivolous: false,
        appeal_until_ms: t_now + 14 * DAY_MS,
    };
    // 1. Unknown case -> NO_CASE
    assert_eq!(h.appeal(id_of(61, 99), person_who(0), 4 * BASE, &first_stays, &gov_judge(), Some(t_now)), no(NO_CASE));
    // 2. Random inspection (no payer) -> NOT_ALLOWED
    let icase = id_of(61, 1);
    let insp = ShownInspect { place: 10, ground: Ground::Nobody {}, issued_ms: t_now };
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Inspect { case: icase }, &[show_inspect(&gov_judge(), icase, &insp, Some(t_now))]), "accepted");
    let first_insp = ShownFirstDecision { place: 10, ..first_stays.clone() };
    assert_eq!(h.appeal(icase, person_who(0), 4 * BASE, &first_insp, &gov_judge(), Some(t_now)), no(NOT_ALLOWED));
    // 3. Wrong signer (not payer) -> NOT_ALLOWED
    assert_eq!(h.appeal(cid1, person_who(1), 4 * BASE, &first_stays, &gov_judge(), Some(t_now)), no(NOT_ALLOWED));
    // 4. Wrong judge -> BAD_JUDGE
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_stays, &other_judge(), Some(t_now)), no(BAD_JUDGE));
    // 5. Wrong place -> CASE_MISMATCH
    let first_wrong_place = ShownFirstDecision { place: 8, ..first_stays.clone() };
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_wrong_place, &gov_judge(), Some(t_now)), no(CASE_MISMATCH));
    // 6. First decision isn't `stays` -> BAD_VERDICT
    let first_struck = ShownFirstDecision { outcome: VerdictOutcome::Struck, ..first_stays.clone() };
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_struck, &gov_judge(), Some(t_now)), no(BAD_VERDICT));
    // 7. `pays` under 4 b -> DEPOSIT_TOO_LOW
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE - 1, &first_stays, &gov_judge(), Some(t_now)), no(DEPOSIT_TOO_LOW));
    // 8. Signer gives > `pays` -> OVERPAID
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(person_who(0), h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(4 * BASE + 1) }],
            vec![h.ask_wish(&Wish::Appeal { pays: Amount::from_u128(4 * BASE), case: cid1 }, vec![])],
            &[show_first(&gov_judge(), cid1, &first_stays, Some(t_now))],
        ),
        no(OVERPAID)
    );
    // 9. After `appeal_until_ms` -> TOO_LATE
    h.set_time(first_stays.appeal_until_ms + 1);
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_stays, &gov_judge(), Some(t_now)), no(TOO_LATE));

    // 10. Valid appeal at exact `appeal_until_ms` -> combines deposit (2*BASE + 4*BASE = 6*BASE)!
    h.set_time(first_stays.appeal_until_ms);
    let t_appeal = h.ledger.now;
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_stays, &gov_judge(), Some(t_appeal)), "accepted");
    let crec1: CaseRecord = h.get_row(&case_key(&cid1)).unwrap();
    assert!(crec1.appealed);
    assert_eq!(crec1.deposit.low(), 6 * BASE);
    // 11. Appealed twice -> ALREADY_APPEALED
    assert_eq!(h.appeal(cid1, person_who(0), 4 * BASE, &first_stays, &gov_judge(), Some(t_appeal)), no(ALREADY_APPEALED));

    // 12. Round-1 verdict after appeal was paid -> REFUSED (BAD_VERDICT)!
    let v_r1 = ShownVerdict {
        card: Some(id_of(99, 7)),
        place: 7,
        round: 1,
        ground: Ground::Name {},
        new_key: None,
        new_who: None,
        final_ms: t_appeal,
        outcome: VerdictOutcome::Stays,
        voucher: VoucherTag::None,
        frivolous: true,
    };
    assert_eq!(h.apply_verdict(cid1, &v_r1, &gov_judge(), Some(t_appeal), vec![person_who(7)]), no(BAD_VERDICT));

    // Round-2 verdict refusals: wrong judge, unfinal, future final_ms, wrong place, wrong ground
    let v_r2 = ShownVerdict { round: 2, ..v_r1.clone() };
    assert_eq!(h.apply_verdict(cid1, &v_r2, &other_judge(), Some(t_appeal), vec![person_who(7)]), no(BAD_JUDGE));
    assert_eq!(h.apply_verdict(cid1, &v_r2, &gov_judge(), None, vec![person_who(7)]), no(NOT_FINAL));
    assert_eq!(h.apply_verdict(cid1, &ShownVerdict { final_ms: t_appeal + 1, ..v_r2.clone() }, &gov_judge(), Some(t_appeal), vec![person_who(7)]), no(NOT_FINAL));
    assert_eq!(h.apply_verdict(cid1, &ShownVerdict { place: 8, ..v_r2.clone() }, &gov_judge(), Some(t_appeal), vec![person_who(7)]), no(CASE_MISMATCH));
    assert_eq!(h.apply_verdict(cid1, &ShownVerdict { ground: Ground::Taken {}, ..v_r2.clone() }, &gov_judge(), Some(t_appeal), vec![person_who(7)]), no(CASE_MISMATCH));

    // Apply frivolous round-2 `stays`: combined 6*BASE deposit split half (3*BASE) to challenged, half to pool!
    let b7_before = h.bal(person_who(7));
    assert_eq!(h.apply_verdict(cid1, &v_r2, &gov_judge(), Some(t_appeal + 1_000), vec![person_who(7)]), "accepted");
    assert_eq!(h.place(7).card, id_of(99, 7));
    assert_eq!(h.bal(person_who(7)), b7_before + 3 * BASE);
    assert_eq!(h.apply_verdict(cid1, &v_r2, &gov_judge(), Some(t_appeal + 1_000), vec![person_who(7)]), no(ALREADY_TAKEN));

    // Cooling-off: place 7 cleared -> 2b refused, 8b accepted
    assert_eq!(h.challenge_named(7, Ground::Nobody {}, 4, person_who(4), 2 * BASE).0, no(DEPOSIT_TOO_LOW));
    assert_eq!(h.challenge_named(7, Ground::Nobody {}, 4, person_who(4), 8 * BASE).0, "accepted");

    // Stale root (< judge_through_ms) refused; valid root strikes place 8 with careless voucher
    let v2 = ShownVerdict {
        card: None,
        place: 8,
        round: 1,
        ground: Ground::Taken {},
        new_key: None,
        new_who: None,
        final_ms: t_appeal,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Careless,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(cid2, &v2, &gov_judge(), Some(t_appeal + 500), vec![person_who(0)]), no(STALE_ROOT));
    assert_eq!(h.apply_verdict(cid2, &v2, &gov_judge(), Some(t_appeal + 1_000), vec![person_who(0)]), "accepted");
    assert_eq!(h.place(1).barred_until, 6);
    assert_eq!(h.admit(1, 30, None), no(CANNOT_VOUCH));

    // Struck person 8 STILL pays freely from their account (Law 5)!
    let b8_before = h.bal(person_who(8));
    let b5_before = h.bal(person_who(5));
    assert_eq!(
        h.submit(
            person_who(8),
            vec![person_who(8)],
            vec![free(person_who(8), h.asset)],
            vec![Give { to: To::Account { owner: person_who(5) }, from: 0, owed: false, amount: Amount::of(777) }],
            vec![],
            &[],
        ),
        "accepted"
    );
    assert_eq!(h.bal(person_who(8)), b8_before - 777);
    assert_eq!(h.bal(person_who(5)), b5_before + 777);

    // Ground::Double verdict on cid3
    let v3 = ShownVerdict {
        card: None,
        place: 9,
        round: 2,
        ground: Ground::Double { other: 7 },
        new_key: None,
        new_who: None,
        final_ms: t_appeal,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(cid3, &v3, &gov_judge(), Some(t_appeal + 1_000), vec![person_who(0)]), "accepted");
    assert_eq!(h.place(9).state, PlaceStatus::Struck);
    assert_eq!(h.place(7).barred_until, 13);
    assert_eq!(h.place(7).penalized_until, 13);

    // Close icase on 10, mature bond at epoch 14, then strike -> ZERO second reward
    let v_i = ShownVerdict {
        card: None,
        place: 10,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: t_appeal,
        outcome: VerdictOutcome::Stays,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(icase, &v_i, &gov_judge(), Some(t_appeal + 1_000), vec![]), "accepted");
    h.set_epoch(14);
    assert_eq!(h.settle(10), "accepted");
    assert_eq!(h.place(10).bond_state, BondStatus::Back);
    let (code, c10) = h.challenge_named(10, Ground::Nobody {}, 4, person_who(4), 2 * BASE);
    assert_eq!(code, "accepted");
    let b4_before = h.bal(person_who(4));
    let t14 = h.ledger.now;
    let v10 = ShownVerdict {
        card: None,
        place: 10,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: t14,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(c10, &v10, &gov_judge(), Some(t14), vec![person_who(4)]), "accepted");
    assert_eq!(h.bal(person_who(4)), b4_before + 2 * BASE);
}

#[test]
fn zk_challenge_16_fields_appeal_by_payer_and_every_zk_refusal() {
    let mut h = Harness::new(None, 70);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.admit(1, 8, None), "accepted");

    let text = sha256(b"unnamed evidence");
    let payer = person_who(50);
    let now = h.ledger.now;
    let now_min = now / 60_000;
    let auth_of = ShownFrom::SelfDomain { domain_id: DomainId::new("authority").unwrap() };
    let seats_path = vec![PathStep::Text { value: "seats".into() }];

    let send_zk = |h: &mut Harness, place: u32, slot: u16, part: ShownPart| -> (String, Id) {
        let wish = Wish::Challenge {
            pays: Amount::from_u128(2 * BASE),
            text,
            payer,
            place,
            ground: Ground::Nobody {},
            by: Challenger::Zk { slot },
        };
        let (code, tx) = h.submit_with_tx(
            payer,
            vec![payer],
            vec![free(payer, h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2 * BASE) }],
            vec![h.ask_wish(&wish, vec![])],
            &[part],
        );
        (code, challenge_case_id(&tx, place))
    };

    let scope0 = challenge_scope(&h.at, 0, 0);
    let purpose7 = challenge_purpose(7, &Ground::Nobody {}, &text, &payer);
    let mark0 = id_of(70, 0);

    // Every Z2 refusal
    let bad_two_bits = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK | 1, now_min, ZK_NOT_ASKED, now_min - 10, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_two_bits).0, no(BAD_ZK));
    let bad_scope = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, challenge_scope(&h.at, 0, 1), purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_scope).0, no(BAD_ZK));
    let purpose8 = challenge_purpose(8, &Ground::Nobody {}, &text, &payer);
    let bad_purpose = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose8, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_purpose).0, no(BAD_ZK));
    let bad_anchor = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", vec![PathStep::Text { value: "other".into() }], COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_anchor).0, no(BAD_ZK));
    let old_root = make_zk_part(auth_of.clone(), Some(now - 14 * DAY_MS - 1), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, old_root).0, no(OLD_ZK_ROOT));
    // §6.4 clock guard: > 10 min ahead refused with `FUTURE_ROOT`; exactly 10 min ahead accepted!
    let future_root = make_zk_part(auth_of.clone(), Some(now + MAX_CLOCK_AHEAD_MS + 1), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, future_root).0, no(FUTURE_ROOT));
    let bad_ub = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, now_min + 5, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_ub).0, no(BAD_ZK));
    let bad_slot = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, challenge_scope(&h.at, 0, 3), purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 3, bad_slot).0, no(TOO_MANY_CHALLENGES));

    // Valid 16-field `ShownZk` proof (at exact +10 min clock guard limit) -> ACCEPTED; `payer` can also speak for unnamed challenger to `appeal`!
    let good = make_zk_part(auth_of.clone(), Some(now + MAX_CLOCK_AHEAD_MS), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, now_min - 100, now_min - 50, scope0, purpose7, mark0);
    let (code, zk_case) = send_zk(&mut h, 7, 0, good);
    assert_eq!(code, "accepted");
    assert!(h.has_row(&mark_key(&mark0)));

    let first_zk = ShownFirstDecision {
        place: 7,
        outcome: VerdictOutcome::Stays,
        decided_ms: now,
        frivolous: false,
        appeal_until_ms: now + 14 * DAY_MS,
    };
    assert_eq!(h.appeal(zk_case, payer, 4 * BASE, &first_zk, &gov_judge(), Some(now)), "accepted");

    // Reusing the SAME mark on place 8 -> MARK_USED
    let reused = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose8, mark0);
    assert_eq!(send_zk(&mut h, 8, 0, reused).0, no(MARK_USED));

    // Pruning mark: too early in same epoch, succeeds in next epoch
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::PruneMark { mark: mark0 }, &[]), no(TOO_EARLY));
    h.set_epoch(1);
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::PruneMark { mark: mark0 }, &[]), "accepted");
    assert!(!h.has_row(&mark_key(&mark0)));

    // ZK disabled -> ZK_DISABLED
    let no_zk_open = Opening {
        zk: None,
        ..default_opening(gold(), gov_judge())
    };
    let mut h2 = Harness::new(Some(no_zk_open), 71);
    assert_eq!(h2.admit(0, 7, None), "accepted");
    let now2 = h2.ledger.now;
    let part2 = make_zk_part(auth_of, Some(now2), "plonky3/v1", "lasting", seats_path, COUNTED_COHORT_MASK, now2 / 60_000, ZK_NOT_ASKED, ZK_NOT_ASKED, challenge_scope(&h2.at, 0, 0), purpose7, id_of(70, 9));
    assert_eq!(send_zk(&mut h2, 7, 0, part2).0, no(ZK_DISABLED));
}

#[test]
fn inspect_pay_pool_short_fund_and_expire() {
    let mut h = Harness::new(None, 80);
    assert_eq!(h.admit(0, 7, None), "accepted"); // pool = 1000, bonds = 2000

    let icase = id_of(80, 1);
    let insp = ShownInspect { place: 7, ground: Ground::Nobody {}, issued_ms: h.ledger.now };
    let t0 = h.ledger.now;
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Inspect { case: icase }, &[show_inspect(&other_judge(), icase, &insp, Some(t0))]), no(BAD_JUDGE));
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Inspect { case: icase }, &[show_inspect(&h.judge, icase, &insp, Some(t0))]), "accepted");
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Inspect { case: icase }, &[show_inspect(&h.judge, icase, &insp, Some(t0))]), no(ALREADY_TAKEN));

    let payee = person_who(5);
    let over_pay = ShownPay { to: payee, case: icase, role: PayRole::Inspector, amount: Amount::of(501) };
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }])],
            &[show_pay(&h.judge, icase, payee, &over_pay, Some(t0))],
        ),
        no(PAY_OVER_CAP)
    );

    let p1 = ShownPay { to: payee, case: icase, role: PayRole::Inspector, amount: Amount::of(500) };
    let p1_s = [show_pay(&h.judge, icase, payee, &p1, Some(t0))];
    let b5 = h.bal(payee);
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }])],
            &p1_s,
        ),
        "accepted"
    );
    assert_eq!(h.bal(payee), b5 + 500);
    assert!(h.has_row(&paid_key(&icase, &payee)));
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }])],
            &p1_s,
        ),
        no(ALREADY_PAID)
    );

    let p2 = ShownPay { to: person_who(6), case: icase, role: PayRole::Inspector, amount: Amount::of(500) };
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(6), case: icase }, vec![Pays { of: h.asset, to: person_who(6) }])],
            &[show_pay(&h.judge, icase, person_who(6), &p2, Some(t0))],
        ),
        "accepted"
    );
    assert_eq!(h.money().pool.low(), 0);
    assert_eq!(h.money().bonds.low(), 2 * BASE);

    // Pool short refuses and leaves bonds untouched
    let p3 = ShownPay { to: person_who(4), case: icase, role: PayRole::Juror, amount: Amount::of(200) };
    let p3_s = [show_pay(&h.judge, icase, person_who(4), &p3, Some(t0))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(4), case: icase }, vec![Pays { of: h.asset, to: person_who(4) }])],
            &p3_s,
        ),
        no(POOL_SHORT)
    );
    assert_eq!(h.bal(h.at), 2 * BASE);

    // `fund` with concurrent payment adds 200 -> now `pay` succeeds!
    assert_eq!(h.fund_with(person_who(0), 200, 200), "accepted");
    assert_eq!(h.money().pool.low(), 200);
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(4), case: icase }, vec![Pays { of: h.asset, to: person_who(4) }])],
            &p3_s,
        ),
        "accepted"
    );

    // `expire` returns combined challenge + appeal deposit (2*BASE + 4*BASE = 6*BASE)!
    assert_eq!(h.admit(1, 8, None), "accepted");
    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    let opened = h.ledger.now;
    let first8 = ShownFirstDecision {
        place: 8,
        outcome: VerdictOutcome::Stays,
        decided_ms: opened,
        frivolous: false,
        appeal_until_ms: opened + 14 * DAY_MS,
    };
    assert_eq!(h.appeal(c8, person_who(2), 4 * BASE, &first8, &gov_judge(), Some(opened)), "accepted");

    h.set_time(opened + EXPIRE_MS - 1);
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Expire { case: c8 }, vec![Pays { of: h.asset, to: person_who(2) }])],
            &[],
        ),
        no(TOO_EARLY)
    );
    h.set_time(opened + EXPIRE_MS);
    let b2 = h.bal(person_who(2));
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Expire { case: c8 }, vec![Pays { of: h.asset, to: person_who(2) }])],
            &[],
        ),
        "accepted"
    );
    assert_eq!(h.bal(person_who(2)), b2 + 6 * BASE);
    assert_eq!(h.place(8).case, None);
    assert_eq!(h.place(2).open_challenges, 0);
}

#[test]
fn rekey_and_ordered_decisions() {
    let mut h = Harness::new(None, 90);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(1);
    assert_eq!(h.settle(7), "accepted");

    // 1. `rekey` with `answered` verdict
    let rk_case = id_of(90, 1);
    let t1 = h.ledger.now;
    let new_who = person_who(100);
    let new_key = person_key(100);
    let v_rk = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: Some(new_key),
        new_who: Some(new_who),
        final_ms: t1,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let s_rk = [show_verdict(&h.judge, rk_case, &v_rk, Some(t1))];

    let mut v_stays_rk = v_rk.clone();
    v_stays_rk.outcome = VerdictOutcome::Stays;
    assert_eq!(
        h.ask_by(vec![new_who, new_key], Wish::Rekey { place: 7, case: id_of(90, 2), key: new_key, who: new_who }, &[show_verdict(&h.judge, id_of(90, 2), &v_stays_rk, Some(t1))]),
        no(BAD_VERDICT)
    );
    assert_eq!(h.ask_by(vec![new_who, person_key(101)], Wish::Rekey { place: 7, case: rk_case, key: person_key(101), who: new_who }, &s_rk), no(KEY_MISMATCH));
    assert_eq!(h.ask_by(vec![new_who], Wish::Rekey { place: 7, case: rk_case, key: new_key, who: new_who }, &s_rk), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![new_who, new_key], Wish::Rekey { place: 7, case: rk_case, key: new_key, who: new_who }, &s_rk), "accepted");
    assert_eq!(h.place(7).who, new_who);
    assert_eq!(h.place(7).key, new_key);
    assert!(!h.has_row(&who_key(&person_who(7))));
    assert!(!h.has_row(&key_key(&person_key(7))));
    assert_eq!(h.get_row::<u32>(&who_key(&new_who)), Some(7));
    assert_eq!(h.get_row::<u32>(&key_key(&new_key)), Some(7));
    assert!(h.has_row(&set_counted_key(&new_key)));
    assert_eq!(h.ask_by(vec![new_who, new_key], Wish::Rekey { place: 7, case: rk_case, key: new_key, who: new_who }, &s_rk), no(ALREADY_TAKEN));

    // 2. Numbered decisions `decide { n }`: order, notice, void decisions, two doublings in one epoch, founder offer, judge change!
    let d1 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { base: Some(Amount::from_u128(BASE * 2)), ..empty_patch() } },
        decided_ms: t1,
    };
    // Out of order (n = 0 or n = 2 before 1) -> WRONG_DECISION
    assert_eq!(h.decide_gov(0, &d1, &gov_judge(), Some(t1)), no(WRONG_DECISION));
    assert_eq!(h.decide_gov(2, &d1, &gov_judge(), Some(t1)), no(WRONG_DECISION));
    // Wrong judge -> BAD_JUDGE
    assert_eq!(h.decide_gov(1, &d1, &other_judge(), Some(t1)), no(BAD_JUDGE));
    // Before notice (decided_ms + config_notice_ms - 1) -> NOT_READY
    h.set_time(t1 + CONFIG_NOTICE_MS - 1);
    assert_eq!(h.decide_gov(1, &d1, &gov_judge(), Some(t1)), no(NOT_READY));

    // At notice: decision 1 doubles base (1000 -> 2000) -> Done!
    h.set_time(t1 + CONFIG_NOTICE_MS);
    let t_ready = h.ledger.now;
    assert_eq!(h.decide_gov(1, &d1, &gov_judge(), Some(t_ready)), "accepted");
    assert_eq!(h.cfg().base.low(), BASE * 2);
    assert_eq!(h.tree().last_decision, 1);
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(1)), Some(DecisionStatus::Done));
    // Sending decision 1 twice -> WRONG_DECISION!
    assert_eq!(h.decide_gov(1, &d1, &gov_judge(), Some(t_ready)), no(WRONG_DECISION));

    // Decision 2 in the SAME epoch: second doubling (2000 -> 4000, within 2x of current 2000,
    // NOT within 2x of epoch start 1000) -> NOT void: waits for next epoch (BASE_STEP_TOO_LARGE)!
    let d2 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { base: Some(Amount::from_u128(BASE * 4)), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(2, &d2, &gov_judge(), Some(t_ready)), no(BASE_STEP_TOO_LARGE));
    assert_eq!(h.tree().last_decision, 1); // NOT consumed!
    assert!(!h.has_row(&decided_key(2)));

    // Advance to epoch 2 -> now decision 2 succeeds (2000 -> 4000)!
    h.set_epoch(2);
    let t2 = h.ledger.now;
    assert_eq!(h.decide_gov(2, &d2, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.cfg().base.low(), BASE * 4);
    assert_eq!(h.tree().last_decision, 2);
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(2)), Some(DecisionStatus::Done));

    // Decision 3: VOID (> 2x from current 4000, i.e. 10000) -> consumed as `Void`, does NOT block decision 4!
    let d3_void = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { base: Some(Amount::from_u128(BASE * 10)), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(3, &d3_void, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.cfg().base.low(), BASE * 4); // unchanged!
    assert_eq!(h.tree().last_decision, 3);
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(3)), Some(DecisionStatus::Void));

    // Decision 4: unreadable bytes at `decision/4` -> consumed as `Void`!
    let bad_cbor = [show_decision_raw(&gov_judge(), 4, vec![0xff, 0x00, 0x42], Some(t2))];
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Decide { n: 4 }, &bad_cbor), "accepted");
    assert_eq!(h.tree().last_decision, 4);
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(4)), Some(DecisionStatus::Void));

    // Decision 5: `founder` decision names founder 110 -> claimed via `found`!
    let d5_founder = ShownDecision {
        what: DecisionWhat::Founder {
            founder: FounderOpening { who: person_who(110), key: person_key(110), card: person_card(110) },
        },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(5, &d5_founder, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(5)), Some(DecisionStatus::Done));
    let offer110: FounderOffer = h.get_row(&founder_key(&person_who(110))).unwrap();
    assert!(!offer110.opening);
    assert_eq!(offer110.until_epoch, 4); // epoch 2 + 2
    assert_eq!(h.found(person_who(110), person_key(110)), "accepted");
    assert_eq!(h.tree().branches, 7);
    assert_eq!(h.tree().next_branches, 8);
    assert!(h.has_row(&set_counted_key(&person_key(110))));
    assert!(!h.has_row(&set_tenured_key(&person_key(110))));
    // R grows at next epoch (epoch 3); added founder tenured at epoch 15 (2 + 13)!
    h.set_epoch(3);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.tree().branches, 8);
    h.set_epoch(15);
    assert_eq!(h.settle(8), "accepted");
    assert!(h.has_row(&set_tenured_key(&person_key(110))));

    // Decision 6: offer `other_judge()` -> writes `judge_offer`, old judge stays in office until `seat_judge`!
    let t15 = h.ledger.now;
    let d6_judge = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(other_judge()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(6, &d6_judge, &gov_judge(), Some(t15)), "accepted");
    assert_eq!(h.cfg().judge, Some(gov_judge()));
    assert_eq!(h.get_row::<Judge>(JUDGE_OFFER_KEY), Some(other_judge()));
    // Before `seat_judge`, `other_judge` cannot decide!
    let d7 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(7, &d7, &other_judge(), Some(t15)), no(BAD_JUDGE));
    // Once `other_judge` answers with `accepts/<contract>`, `seat_judge` installs it and numbers go on!
    assert_eq!(h.seat_judge(&other_judge(), Some(t15)), "accepted");
    assert_eq!(h.cfg().judge, Some(other_judge()));
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    assert_eq!(h.decide_gov(7, &d7, &gov_judge(), Some(t15)), no(BAD_JUDGE));
    assert_eq!(h.decide_gov(7, &d7, &other_judge(), Some(t15)), "accepted");
    assert_eq!(h.cfg().zk, None);
    assert_eq!(h.tree().last_decision, 7);
}

#[test]
fn config_bounds_size_future_decided_and_clock_guard() {
    // Helper to attempt an opening and return its ledger result code.
    let try_open_at = |opening: Opening, salt: u8, at_ms: u64| -> String {
        let program = module("admission");
        let pid = sha256(&program);
        let mut l = Ledger::new(std::slice::from_ref(&program));
        l.now = at_ms;
        let first_bytes: Bytes = encode(&opening).into();
        let salt_id = [salt; 32];
        let at = account_id(&First { salt: salt_id, input: first_bytes.clone(), program: pid });
        let a = Ask {
            at,
            fuel: ASK_FUEL,
            pays: vec![],
            first: Some(Begins { salt: salt_id, input: first_bytes }),
            input: None,
            reads: vec![],
            brings: None,
            program: pid,
            max_gives: None,
            for_signers: None,
        };
        l.code(ALICE, Deal { asks: vec![a], ..deal(ALICE, 1) })
    };

    // Helper to pad `zk.anchor_path` so the encoded `Config` with `judge` seated is `target_len` bytes exact.
    let pad_zk_for_exact_config_len = |base_cfg: &Config, judge: &Judge, target_len: usize| -> ZkConfig {
        let mut zk = base_cfg.zk.clone().unwrap_or_else(default_zk_config);
        zk.anchor_path = vec![PathStep::Bytes { value: vec![0xab; 500].into() }];
        let probe = Config { zk: Some(zk.clone()), judge: Some(judge.clone()), ..base_cfg.clone() };
        let probe_len = encode(&probe).len();
        assert!(target_len >= probe_len, "target_len {target_len} < probe_len {probe_len}");
        let pad_len = 500 + (target_len - probe_len);
        zk.anchor_path = vec![PathStep::Bytes { value: vec![0xab; pad_len].into() }];
        let exact = Config { zk: Some(zk.clone()), judge: Some(judge.clone()), ..base_cfg.clone() };
        assert_eq!(encode(&exact).len(), target_len);
        zk
    };

    let t_open = 1_000 * DAY_MS;
    let base_open = || default_opening(gold(), gov_judge());

    // 1. `config_notice_ms`: 4 to 28 days in opening (limits and 1 ms beyond)
    let mut o = base_open();
    o.config_notice_ms = MIN_CONFIG_NOTICE_MS - 1;
    assert_eq!(try_open_at(o, 1, t_open), no(contract::MALFORMED));
    let mut o = base_open();
    o.config_notice_ms = MIN_CONFIG_NOTICE_MS;
    assert_eq!(try_open_at(o, 2, t_open), "accepted");
    let mut o = base_open();
    o.config_notice_ms = MAX_CONFIG_NOTICE_MS;
    assert_eq!(try_open_at(o, 3, t_open), "accepted");
    let mut o = base_open();
    o.config_notice_ms = MAX_CONFIG_NOTICE_MS + 1;
    assert_eq!(try_open_at(o, 4, t_open), no(contract::MALFORMED));

    // 2. `epoch_ms`: 1 to 56 days in opening (limits and 1 ms beyond)
    let mut o = base_open();
    o.epoch_ms = MIN_EPOCH_MS - 1;
    assert_eq!(try_open_at(o, 5, t_open), no(contract::MALFORMED));
    let mut o = base_open();
    o.epoch_ms = MIN_EPOCH_MS;
    assert_eq!(try_open_at(o, 6, t_open), "accepted");
    let mut o = base_open();
    o.epoch_ms = MAX_EPOCH_MS;
    assert_eq!(try_open_at(o, 7, t_open), "accepted");
    let mut o = base_open();
    o.epoch_ms = MAX_EPOCH_MS + 1;
    assert_eq!(try_open_at(o, 8, t_open), no(contract::MALFORMED));

    // 3. `pool_most`: >= 6 * inspector + 32 * juror in opening (limit and 1 unit below)
    let min_pm = min_pool_most(500, 200).unwrap();
    assert_eq!(min_pm, 9_400);
    let mut o = base_open();
    o.pool_most = Amount::from_u128(min_pm - 1);
    assert_eq!(try_open_at(o, 9, t_open), no(contract::MALFORMED));
    let mut o = base_open();
    o.pool_most = Amount::from_u128(min_pm);
    assert_eq!(try_open_at(o, 10, t_open), "accepted");

    // 4. `zk.max_root_age_ms`: 1 hour to 14 days in opening (limits and 1 ms beyond)
    let mut o = base_open();
    o.zk.as_mut().unwrap().max_root_age_ms = MIN_ZK_ROOT_AGE_MS - 1;
    assert_eq!(try_open_at(o, 11, t_open), no(contract::MALFORMED));
    let mut o = base_open();
    o.zk.as_mut().unwrap().max_root_age_ms = MIN_ZK_ROOT_AGE_MS;
    assert_eq!(try_open_at(o, 12, t_open), "accepted");
    let mut o = base_open();
    o.zk.as_mut().unwrap().max_root_age_ms = MAX_ZK_ROOT_AGE_MS;
    assert_eq!(try_open_at(o, 13, t_open), "accepted");
    let mut o = base_open();
    o.zk.as_mut().unwrap().max_root_age_ms = MAX_ZK_ROOT_AGE_MS + 1;
    assert_eq!(try_open_at(o, 14, t_open), no(contract::MALFORMED));

    // 5. `zk.verifier` <= 128 bytes in opening
    let mut o = base_open();
    o.zk.as_mut().unwrap().verifier = "v".repeat(MAX_VERIFIER_BYTES).into();
    assert_eq!(try_open_at(o, 15, t_open), "accepted");
    let mut o = base_open();
    o.zk.as_mut().unwrap().verifier = "v".repeat(MAX_VERIFIER_BYTES + 1).into();
    assert_eq!(try_open_at(o, 16, t_open), no(contract::MALFORMED));

    // 6. Encoded `Config` size in opening: exact 4,096 B accepted, exact 4,097 B refused
    let probe_open = base_open();
    let probe_cfg = Config {
        zk: probe_open.zk.clone(),
        pay: probe_open.pay.clone(),
        base: probe_open.base,
        sink: probe_open.sink.clone(),
        asset: probe_open.asset,
        judge: None,
        begun_ms: t_open,
        epoch_ms: probe_open.epoch_ms,
        pool_most: probe_open.pool_most,
        config_notice_ms: probe_open.config_notice_ms,
    };
    let mut o4096 = base_open();
    o4096.zk = Some(pad_zk_for_exact_config_len(&probe_cfg, &probe_open.judge, MAX_CONFIG_BYTES));
    assert_eq!(try_open_at(o4096, 17, t_open), "accepted");
    let mut o4097 = base_open();
    o4097.zk = Some(pad_zk_for_exact_config_len(&probe_cfg, &probe_open.judge, MAX_CONFIG_BYTES + 1));
    assert_eq!(try_open_at(o4097, 18, t_open), no(contract::MALFORMED));

    // ---- Now test every bound, 4,096/4,097 B, `decided_ms` in future, void replacement, and clock guard on `decide` ----
    let mut h = Harness::new(None, 95);
    let mut next_n = 1u32;
    let mut run_patch = |h: &mut Harness, patch: ConfigPatch, expect: DecisionStatus| {
        let n = next_n;
        next_n += 1;
        let t0 = h.ledger.now;
        let notice = h.cfg().config_notice_ms;
        h.set_time(t0 + notice);
        let now = h.ledger.now;
        let d = ShownDecision { what: DecisionWhat::Config { patch }, decided_ms: t0 };
        assert_eq!(h.decide_gov(n, &d, &gov_judge(), Some(now)), "accepted");
        assert_eq!(h.get_row::<DecisionStatus>(&decided_key(n)), Some(expect));
    };

    // `config_notice_ms` in `decide`
    run_patch(&mut h, ConfigPatch { config_notice_ms: Some(MIN_CONFIG_NOTICE_MS - 1), ..empty_patch() }, DecisionStatus::Void);
    run_patch(&mut h, ConfigPatch { config_notice_ms: Some(MAX_CONFIG_NOTICE_MS + 1), ..empty_patch() }, DecisionStatus::Void);
    run_patch(&mut h, ConfigPatch { config_notice_ms: Some(MIN_CONFIG_NOTICE_MS), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(h.cfg().config_notice_ms, MIN_CONFIG_NOTICE_MS);
    run_patch(&mut h, ConfigPatch { config_notice_ms: Some(MAX_CONFIG_NOTICE_MS), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(h.cfg().config_notice_ms, MAX_CONFIG_NOTICE_MS);
    run_patch(&mut h, ConfigPatch { config_notice_ms: Some(CONFIG_NOTICE_MS), ..empty_patch() }, DecisionStatus::Done);

    // `pool_most` and raising `pay` without raising `pool_most`
    run_patch(&mut h, ConfigPatch { pool_most: Some(Amount::from_u128(min_pm - 1)), ..empty_patch() }, DecisionStatus::Void);
    run_patch(&mut h, ConfigPatch { pool_most: Some(Amount::from_u128(min_pm)), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(h.cfg().pool_most.low(), min_pm);
    // Raising `pay.inspector` from 500 -> 1000 needs 6*1000 + 32*200 = 12,400 > 9,400 -> Void!
    let higher_pay = PayCaps { inspector: Amount::of(1_000), juror: Amount::of(200), random: Amount::of(300) };
    run_patch(&mut h, ConfigPatch { pay: Some(higher_pay.clone()), ..empty_patch() }, DecisionStatus::Void);
    assert_eq!(h.cfg().pay.inspector.low(), 500);
    // Raising both `pay` and `pool_most` together to exact 12,400 -> Done!
    run_patch(
        &mut h,
        ConfigPatch { pay: Some(higher_pay), pool_most: Some(Amount::from_u128(12_400)), ..empty_patch() },
        DecisionStatus::Done,
    );
    assert_eq!(h.cfg().pay.inspector.low(), 1_000);
    assert_eq!(h.cfg().pool_most.low(), 12_400);

    // `zk.max_root_age_ms` and `zk.verifier` in `decide`
    let mut zk_low = default_zk_config();
    zk_low.max_root_age_ms = MIN_ZK_ROOT_AGE_MS - 1;
    run_patch(&mut h, ConfigPatch { zk: Some(zk_low), ..empty_patch() }, DecisionStatus::Void);
    let mut zk_high = default_zk_config();
    zk_high.max_root_age_ms = MAX_ZK_ROOT_AGE_MS + 1;
    run_patch(&mut h, ConfigPatch { zk: Some(zk_high), ..empty_patch() }, DecisionStatus::Void);
    let mut zk_min = default_zk_config();
    zk_min.max_root_age_ms = MIN_ZK_ROOT_AGE_MS;
    run_patch(&mut h, ConfigPatch { zk: Some(zk_min), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(h.cfg().zk.unwrap().max_root_age_ms, MIN_ZK_ROOT_AGE_MS);
    let mut zk_max = default_zk_config();
    zk_max.max_root_age_ms = MAX_ZK_ROOT_AGE_MS;
    run_patch(&mut h, ConfigPatch { zk: Some(zk_max), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(h.cfg().zk.unwrap().max_root_age_ms, MAX_ZK_ROOT_AGE_MS);

    let mut zk_v128 = default_zk_config();
    zk_v128.verifier = "x".repeat(MAX_VERIFIER_BYTES).into();
    run_patch(&mut h, ConfigPatch { zk: Some(zk_v128), ..empty_patch() }, DecisionStatus::Done);
    let mut zk_v129 = default_zk_config();
    zk_v129.verifier = "x".repeat(MAX_VERIFIER_BYTES + 1).into();
    run_patch(&mut h, ConfigPatch { zk: Some(zk_v129), ..empty_patch() }, DecisionStatus::Void);

    // Exact 4,096 B vs 4,097 B `Config` in `decide`
    let cur_cfg = h.cfg();
    let cur_judge = cur_cfg.judge.clone().unwrap();
    let zk_4097 = pad_zk_for_exact_config_len(&cur_cfg, &cur_judge, MAX_CONFIG_BYTES + 1);
    run_patch(&mut h, ConfigPatch { zk: Some(zk_4097), ..empty_patch() }, DecisionStatus::Void);
    let zk_4096 = pad_zk_for_exact_config_len(&cur_cfg, &cur_judge, MAX_CONFIG_BYTES);
    run_patch(&mut h, ConfigPatch { zk: Some(zk_4096), ..empty_patch() }, DecisionStatus::Done);
    assert_eq!(encode(&h.cfg()).len(), MAX_CONFIG_BYTES);

    // Offering a slightly larger judge while `Config` is already 4,096 B would exceed 4,096 B on `seat_judge` -> Void!
    let longer_judge = Judge {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("gov-longer-domain-name").unwrap() },
        prefix: vec![PathStep::Text { value: "topic".into() }, PathStep::Text { value: "gov-long".into() }],
    };
    run_patch(&mut h, ConfigPatch { judge: Some(longer_judge), ..empty_patch() }, DecisionStatus::Void);
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    // Reset `zk` to compact config for subsequent checks
    run_patch(&mut h, ConfigPatch { zk: Some(default_zk_config()), ..empty_patch() }, DecisionStatus::Done);

    // `decided_ms` in the future (`decided_ms > through_ms`): VOID AT ONCE before notice, does not block next decision!
    let n_fut = next_n;
    next_n += 1;
    let now = h.ledger.now;
    let d_future = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: now + 1,
    };
    assert_eq!(h.decide_gov(n_fut, &d_future, &gov_judge(), Some(now)), "accepted");
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(n_fut)), Some(DecisionStatus::Void));
    assert!(h.cfg().zk.is_some()); // not applied

    // Replacing an unexecuted decision row (waiting for notice) with a void one at a newer root: last shown state counts!
    let n_rep = next_n;
    next_n += 1;
    let d_wait = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: now,
    };
    assert_eq!(h.decide_gov(n_rep, &d_wait, &gov_judge(), Some(now)), no(NOT_READY));
    h.set_time(now + HOUR_MS);
    let t_rep = h.ledger.now;
    let d_replaced_void = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: t_rep + 1, // replaced by governance with a void decision
    };
    assert_eq!(h.decide_gov(n_rep, &d_replaced_void, &gov_judge(), Some(t_rep)), "accepted");
    assert_eq!(h.get_row::<DecisionStatus>(&decided_key(n_rep)), Some(DecisionStatus::Void));

    // Clock guard (`through_ms > q.at_ms + 10 min` -> `FUTURE_ROOT`, exact `+ 10 min` accepted) on judge rows!
    let n_clk = next_n;
    let t_clk = h.ledger.now;
    let d_ok = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: t_clk - h.cfg().config_notice_ms,
    };
    assert_eq!(
        h.decide_gov(n_clk, &d_ok, &gov_judge(), Some(t_clk + MAX_CLOCK_AHEAD_MS + 1)),
        no(FUTURE_ROOT)
    );
    assert_eq!(
        h.decide_gov(n_clk, &d_ok, &gov_judge(), Some(t_clk + MAX_CLOCK_AHEAD_MS)),
        "accepted"
    );
    assert_eq!(h.cfg().zk, None);
}

#[test]
fn judge_offer_never_answers_answers_and_taken_back() {
    // 1. Fresh opening: judge starts as `judge_offer`, `cfg.judge == None`.
    let mut h = Harness::new_unclaimed(None, 96);
    for i in 0..7u32 {
        assert_eq!(h.found(person_who(i), person_key(i)), "accepted");
    }
    let now = h.ledger.now;
    // Before `seat_judge`: `admit`, `decide`, `inspect` and `challenge` are all refused with `NO_JUDGE`.
    assert_eq!(h.admit(0, 7, None), no(NO_JUDGE));
    let early = h.challenge_named(1, Ground::Nobody {}, 0, person_who(0), 2 * BASE).0;
    assert_eq!(early, no(NO_JUDGE));
    let dummy_dec = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: now - CONFIG_NOTICE_MS,
    };
    assert_eq!(h.decide_gov(1, &dummy_dec, &gov_judge(), Some(now)), no(NO_JUDGE));
    let insp = ShownInspect { place: 0, ground: Ground::Nobody {}, issued_ms: now };
    assert_eq!(
        h.ask_by(vec![person_who(0)], Wish::Inspect { case: id_of(96, 1) }, &[show_inspect(&gov_judge(), id_of(96, 1), &insp, Some(now))]),
        no(NO_JUDGE)
    );

    // `seat_judge` refusals: wrong judge, unfinal root, future root (> 10 min), missing row
    assert_eq!(h.seat_judge(&other_judge(), Some(now)), no(BAD_JUDGE));
    assert_eq!(h.seat_judge(&gov_judge(), None), no(NOT_FINAL));
    assert_eq!(h.seat_judge(&gov_judge(), Some(now + MAX_CLOCK_AHEAD_MS + 1)), no(FUTURE_ROOT));
    let wrong_accepts = [show_accepts(&gov_judge(), id_of(96, 99), Some(now))];
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::SeatJudge {}, &wrong_accepts), no(NOT_FOUND));

    // Seat the opening judge at exact +10 min clock guard limit -> accepted; second `seat_judge` -> NOT_FOUND
    assert_eq!(h.seat_judge(&gov_judge(), Some(now + MAX_CLOCK_AHEAD_MS)), "accepted");
    assert_eq!(h.cfg().judge, Some(gov_judge()));
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    assert_eq!(h.seat_judge(&gov_judge(), Some(now + MAX_CLOCK_AHEAD_MS)), no(NOT_FOUND));
    assert_eq!(h.admit(0, 7, None), "accepted");

    let judge_silent = Judge {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("silent-gov").unwrap() },
        prefix: vec![PathStep::Text { value: "topic".into() }, PathStep::Text { value: "gov".into() }],
    };
    let judge_b = Judge {
        of: ShownFrom::SelfDomain { domain_id: DomainId::new("gov-b").unwrap() },
        prefix: vec![PathStep::Text { value: "topic".into() }, PathStep::Text { value: "gov".into() }],
    };

    // 2. A judge that NEVER answers: old judge stays in office and its decisions go on!
    let t1 = h.ledger.now + MAX_CLOCK_AHEAD_MS;
    h.set_time(t1 + CONFIG_NOTICE_MS);
    let t2 = h.ledger.now;
    let d1 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(judge_silent.clone()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(1, &d1, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.cfg().judge, Some(gov_judge()));
    assert_eq!(h.get_row::<Judge>(JUDGE_OFFER_KEY), Some(judge_silent.clone()));
    // `judge_silent` never answered -> cannot decide; `gov_judge` STILL decides decision 2!
    let d2 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { pool_most: Some(Amount::from_u128(60_000)), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(2, &d2, &judge_silent, Some(t2)), no(BAD_JUDGE));
    assert_eq!(h.decide_gov(2, &d2, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.cfg().pool_most.low(), 60_000);

    // 3. Taking back the offer via `clear_judge_offer: true` drops `judge_offer`!
    let d3 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_judge_offer: true, ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(3, &d3, &gov_judge(), Some(t2)), "accepted");
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    assert_eq!(h.seat_judge(&judge_silent, Some(t2)), no(NOT_FOUND));

    // Replacing an offer (`judge_silent` -> `judge_b`), then taking it back by re-naming current `gov_judge`
    let d4 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(judge_silent.clone()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(4, &d4, &gov_judge(), Some(t2)), "accepted");
    let d5 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(judge_b.clone()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(5, &d5, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.get_row::<Judge>(JUDGE_OFFER_KEY), Some(judge_b.clone()));
    assert_eq!(h.seat_judge(&judge_silent, Some(t2)), no(BAD_JUDGE));
    let d6 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(gov_judge()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(6, &d6, &gov_judge(), Some(t2)), "accepted");
    assert!(!h.has_row(JUDGE_OFFER_KEY));

    // 4. A judge that DOES answer (`judge_b`): takes over and decision numbers go on!
    let d7 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { judge: Some(judge_b.clone()), ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(7, &d7, &gov_judge(), Some(t2)), "accepted");
    assert_eq!(h.seat_judge(&judge_b, Some(t2)), "accepted");
    assert_eq!(h.cfg().judge, Some(judge_b.clone()));
    assert!(!h.has_row(JUDGE_OFFER_KEY));
    let d8 = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: t1,
    };
    assert_eq!(h.decide_gov(8, &d8, &gov_judge(), Some(t2)), no(BAD_JUDGE));
    assert_eq!(h.decide_gov(8, &d8, &judge_b, Some(t2)), "accepted");
    assert_eq!(h.cfg().zk, None);
    assert_eq!(h.tree().last_decision, 8);
}

#[test]
fn vouching_depth_leave_challenge_and_adopt_refusals() {
    let mut h = Harness::new(None, 110);
    assert_eq!(h.admit(0, 7, None), "accepted");

    let wish = Wish::Admit { pays: Amount::from_u128(3 * BASE), key: person_key(8), who: person_who(8), voucher: 0, card: person_card(8) };
    assert_eq!(h.ask_by(vec![person_who(8), person_key(8)], wish, &[]), no(NOT_ALLOWED));

    let challenge = |payer: Id, by: u32, place: u32| Wish::Challenge {
        pays: Amount::from_u128(8 * BASE),
        text: sha256(b"t"),
        payer,
        place,
        ground: Ground::Nobody {},
        by: Challenger::Named { place: by },
    };
    assert_eq!(h.ask_by(vec![person_who(5)], challenge(person_who(5), 1, 7), &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_who(1)], challenge(person_who(5), 1, 7), &[]), no(NOT_ALLOWED));

    let (code, c0) = h.challenge_named(0, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.admit(0, 8, None), no(CANNOT_VOUCH));
    assert_eq!(h.challenge_named(0, Ground::Nobody {}, 2, person_who(2), 2 * BASE).0, no(CANNOT_CHALLENGE));

    assert_eq!(h.decide_case(c0, 0, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.admit(0, 8, None), no(CANNOT_VOUCH));
    assert_eq!(h.leave(2, person_who(2)), "accepted");
    assert_eq!(h.admit(2, 8, None), no(CANNOT_VOUCH));

    let (_, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(h.decide_case(c7, 7, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));
    assert_eq!(h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 8 * BASE).0, no(CANNOT_CHALLENGE));

    let mut tree = h.tree();
    tree.x = 40 * admission_rules::Q;
    h.patch_row(TREE_KEY, &tree);
    let mut deep = h.place(1);
    deep.depth = 32;
    h.patch_row(&place_key(1), &deep);
    assert_eq!(h.admit(1, 9, None), no(TOO_DEEP));
    deep.depth = 31;
    h.patch_row(&place_key(1), &deep);
    assert_eq!(h.admit(1, 9, None), "accepted");
    assert_eq!(h.place(h.tree().places - 1).depth, 32);
}

#[test]
fn adopt_signers_and_guard_who_may_not_vouch() {
    let mut h = Harness::new(None, 111);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(1, 9, None), "accepted");
    let (_, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(h.decide_case(c7, 7, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");

    assert_eq!(h.adopt(8, 9, None), no(CANNOT_VOUCH));
    assert_eq!(h.ask_by(vec![person_who(8)], Wish::Adopt { pays: Amount::from_u128(2 * BASE), guard: 1, place: 8 }, &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_who(1)], Wish::Adopt { pays: Amount::from_u128(2 * BASE), guard: 1, place: 8 }, &[]), no(NOT_ALLOWED));
}

#[test]
fn what_is_not_there_and_who_is_not_the_judge() {
    let mut h = Harness::new(None, 112);
    let anybody = vec![person_who(0)];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Settle { place: 999 }, &[]), no(NO_PLACE));
    assert_eq!(h.ask_by(anybody.clone(), Wish::Verdict { case: id_of(112, 1) }, &[]), no(NO_CASE));
    assert_eq!(h.ask_by(anybody.clone(), Wish::Expire { case: id_of(112, 1) }, &[]), no(NO_CASE));

    let now = h.ledger.now;
    let d = ShownDecision {
        what: DecisionWhat::Config { patch: ConfigPatch { clear_zk: true, ..empty_patch() } },
        decided_ms: now - CONFIG_NOTICE_MS,
    };
    let other = [show_decision(&gov_judge(), 2, &d, Some(now))];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Decide { n: 1 }, &other), no(NOT_FOUND));
    let forged = [show_decision(&other_judge(), 1, &d, Some(now))];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Decide { n: 1 }, &forged), no(BAD_JUDGE));

    let payee = person_who(5);
    let pay = ShownPay { to: payee, case: id_of(112, 2), role: PayRole::Juror, amount: Amount::of(1) };
    let forged_pay = [show_pay(&other_judge(), id_of(112, 2), payee, &pay, Some(now))];
    assert_eq!(h.ask_by(anybody, Wish::Pay { payee, case: id_of(112, 2) }, &forged_pay), no(BAD_JUDGE));
}

#[test]
fn the_most_founders_there_can_be() {
    let mut h = Harness::new(None, 113);
    let opening = Opening {
        founders: founders(64),
        ..default_opening(gold(), gov_judge())
    };
    let mut most = Harness::new(Some(opening), 114);
    assert_eq!(most.tree().next_branches, 64);
    assert_eq!(most.admit(63, 100, None), "accepted");
    most.set_epoch(2);
    assert_eq!(most.turn(), "accepted");
    assert_eq!(most.tree().branches, 64);
    assert_eq!(most.settle(64), "accepted");

    // A 65th founder cannot claim via `found` -> TOO_DEEP!
    let now = h.ledger.now;
    let mut tree = h.tree();
    tree.next_branches = 64;
    h.patch_row(TREE_KEY, &tree);
    let d = ShownDecision {
        what: DecisionWhat::Founder {
            founder: FounderOpening { who: person_who(150), key: person_key(150), card: person_card(150) },
        },
        decided_ms: now - CONFIG_NOTICE_MS,
    };
    assert_eq!(h.decide_gov(1, &d, &gov_judge(), Some(now)), "accepted");
    assert_eq!(h.found(person_who(150), person_key(150)), no(TOO_DEEP));
}

#[test]
fn a_second_complicit_finding_takes_nothing_more_from_the_voucher_above() {
    let mut h = Harness::new(None, 115);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    let (_, c8) = h.challenge_named(8, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    let (_, c9) = h.challenge_named(9, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(h.decide_case(c8, 8, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).bond.low(), BASE);
    assert_eq!(h.decide_case(c9, 9, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(2)]), "accepted");
    assert_eq!(h.place(7).bond.low(), BASE);
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.money().bonds.low(), BASE);
    assert_eq!(h.bal(h.at), h.money().total().unwrap());
}

#[test]
fn a_silent_verdict_on_a_lapsed_place_closes_the_case() {
    let mut h = Harness::new(None, 116);
    assert_eq!(h.admit(0, 7, None), "accepted");
    let (_, first) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(h.decide_case(first, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    h.set_epoch(13);
    assert_eq!(h.settle(7), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Lapsed);

    let (code, second) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let before = h.bal(person_who(1));
    assert_eq!(h.decide_case(second, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.bal(person_who(1)), before + 2 * BASE);
    let p = h.place(7);
    assert_eq!((p.state, p.case, p.silent_since), (PlaceStatus::Lapsed, None, None));
    assert_eq!(h.place(1).open_challenges, 0);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 = self.0.wrapping_mul(0x2545_f491_4f6c_dd1d);
        self.0 >> 16
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % (n as u64)) as usize
    }
}

/// Assert all 8 laws of §6.4 on `h` against tracked ghost history.
fn assert_all_eight_laws(
    h: &Harness,
    immutable: &BTreeMap<u32, (u16, Option<u32>, u16)>,
    verdicts: &BTreeMap<u32, BTreeSet<&'static str>>,
    bond_seen_terminal: &mut BTreeMap<(u32, Option<u32>, u32), BondStatus>,
    penalty_hwm: &mut BTreeMap<u32, (bool, u32, u32)>,
) {
    let tree = h.tree();
    let money = h.money();
    let places: Vec<Place> = (0..tree.places).map(|i| h.place(i)).collect();

    // Law 1: balance >= bonds + deposits + pool, exact held bonds & open deposits, no bond both back & slashed.
    let total_tracked = money.total().expect("money total fits u128");
    assert!(
        h.bal(h.at) >= total_tracked,
        "Law 1 violated: balance {} < tracked {}",
        h.bal(h.at),
        total_tracked
    );
    let sum_held_bonds: u128 = places
        .iter()
        .filter(|p| p.bond_state == BondStatus::Held)
        .map(|p| p.bond.low())
        .sum();
    assert_eq!(money.bonds.low(), sum_held_bonds, "Law 1: money.bonds mismatch");

    let mut sum_open_deposits: u128 = 0;
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        if let Some(cid) = p.case {
            let crec: CaseRecord = h.get_row(&case_key(&cid)).expect("open case row exists");
            sum_open_deposits += crec.deposit.low();
        }
        if p.bond_state != BondStatus::Held {
            let key = (pid, p.guard, p.bond_epoch);
            if let Some(&prev) = bond_seen_terminal.get(&key) {
                assert_eq!(prev, p.bond_state, "Law 1: bond for {key:?} changed terminal state");
            } else {
                bond_seen_terminal.insert(key, p.bond_state);
            }
        }
    }
    assert_eq!(money.deposits.low(), sum_open_deposits, "Law 1: money.deposits mismatch");

    // Law 2: `size`, `open`, `layer/<d>`, and `fresh/<slot>/<d>` are exact!
    let mut expected_size = vec![0u32; places.len()];
    let mut expected_open = vec![0u32; places.len()];
    let r = tree.next_branches as usize;
    let mut expected_layer = vec![vec![0u32; r]; usize::from(tree.max_depth) + 1];
    let mut expected_fresh = vec![vec![vec![0u32; r]; usize::from(tree.max_depth) + 1]; 4];

    for (i, p) in places.iter().enumerate() {
        if matches!(p.state, PlaceStatus::Live | PlaceStatus::Dormant) {
            let mut cur = Some(i as u32);
            while let Some(id) = cur {
                expected_size[id as usize] += 1;
                cur = places[id as usize].voucher;
            }
            let d = usize::from(p.depth);
            let b = usize::from(p.branch);
            if is_seasoned(p.epoch, tree.epoch, p.voucher.is_none()) {
                expected_layer[d][b] += 1;
            } else {
                expected_fresh[(p.epoch % 4) as usize][d][b] += 1;
            }
        }
        if p.bond_state == BondStatus::Held {
            let poster = p.guard.or(p.voucher).expect("held bond has poster");
            expected_open[poster as usize] += 1;
        }
    }
    for (i, p) in places.iter().enumerate() {
        assert_eq!(p.size, expected_size[i], "Law 2: size mismatch at place {i}");
        assert_eq!(p.open, expected_open[i], "Law 2: open mismatch at place {i}");
    }
    for d in 1..=tree.max_depth {
        let mut got_l = h.get_row::<Vec<u32>>(&layer_key(d)).unwrap_or_default();
        got_l.resize(r, 0);
        assert_eq!(got_l, expected_layer[usize::from(d)], "Law 2: layer/{d} mismatch");
        for slot in 0..4u32 {
            let mut got_f = h.get_row::<Vec<u32>>(&fresh_key(slot, d)).unwrap_or_default();
            got_f.resize(r, 0);
            assert_eq!(got_f, expected_fresh[slot as usize][usize::from(d)], "Law 2: fresh/{slot}/{d} mismatch");
        }
    }

    // Law 3: one `who` and one `key` lead to one place, WHATEVER its state (permanent for life)!
    let mut all_who: BTreeMap<Id, u32> = BTreeMap::new();
    let mut all_key: BTreeMap<Id, u32> = BTreeMap::new();
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        assert!(all_who.insert(p.who, pid).is_none(), "Law 3: duplicate who across places");
        assert!(all_key.insert(p.key, pid).is_none(), "Law 3: duplicate key across places");
        assert_eq!(h.get_row::<u32>(&who_key(&p.who)), Some(pid), "Law 3: missing who index at place {pid}");
        assert_eq!(h.get_row::<u32>(&key_key(&p.key)), Some(pid), "Law 3: missing key index at place {pid}");
    }
    for ((topic, table, key), val) in &h.ledger.is.state.book {
        if *topic != Topic::State(h.at) || *table != Table::State {
            continue;
        }
        if let Some(w) = key.strip_prefix(b"who/") {
            let wid: Id = w.try_into().unwrap();
            let pid: u32 = decode(val).unwrap();
            assert_eq!(all_who.get(&wid), Some(&pid), "Law 3: stale who row");
        } else if let Some(k) = key.strip_prefix(b"key/") {
            let kid: Id = k.try_into().unwrap();
            let pid: u32 = decode(val).unwrap();
            assert_eq!(all_key.get(&kid), Some(&pid), "Law 3: stale key row");
        } else if key.starts_with(b"sets/counted/") {
            // Law 4: every row in `sets/counted` belongs to a live, old enough, unpenalized, unmarked place.
            let entry: SetEntry = decode(val).unwrap();
            let p = &places[entry.place as usize];
            assert_eq!(p.state, PlaceStatus::Live, "Law 4: counted place not Live");
            assert!(!p.orphan, "Law 4: counted place is marked orphan");
            assert!(
                is_counted(p.state.to_rules(), p.epoch, tree.epoch, p.voucher.is_none(), p.orphan, p.penalized_until),
                "Law 4: counted place fails is_counted"
            );
        }
    }

    // Law 6: depth, voucher and branch of every place never change.
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        assert_eq!(
            immutable.get(&pid),
            Some(&(p.depth, p.voucher, p.branch)),
            "Law 6: depth/voucher/branch mutated at place {pid}"
        );
    }

    // Law 7: `complicit` is never unset; `barred_until` and `penalized_until` never fall!
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        if let Some(&(was_comp, prev_bar, prev_pen)) = penalty_hwm.get(&pid) {
            if was_comp {
                assert!(p.complicit, "Law 7: complicit unset at place {pid}");
            }
            assert!(p.barred_until >= prev_bar, "Law 7: barred_until fell at place {pid}");
            assert!(p.penalized_until >= prev_pen, "Law 7: penalized_until fell at place {pid}");
        }
        penalty_hwm.insert(pid, (p.complicit, p.barred_until, p.penalized_until));
    }

    // Law 8: without a shown verdict nobody is struck, and no bond is slashed except by verdict or silence or bad poster.
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        let seen = verdicts.get(&pid);
        if p.state == PlaceStatus::Struck {
            assert!(seen.is_some_and(|s| s.contains("struck")), "Law 8: place {pid} struck without verdict");
        }
        if p.bond_state == BondStatus::Slashed {
            let by_own_verdict = seen.is_some_and(|s| s.contains("struck") || s.contains("silent"));
            let by_poster = p
                .guard
                .or(p.voucher)
                .is_some_and(|poster_id| places[poster_id as usize].state == PlaceStatus::Struck || places[poster_id as usize].complicit);
            assert!(by_own_verdict || by_poster, "Law 8: bond of place {pid} slashed without verdict");
        }
    }
}

#[test]
fn random_2000_asks_preserve_all_eight_laws() {
    let opening = Opening {
        zk: Some(default_zk_config()),
        // 6*100 + 32*100 = 3,800 <= pool_most (4 * BASE = 4,000)
        pay: PayCaps { inspector: Amount::of(100), juror: Amount::of(100), random: Amount::of(100) },
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(4 * BASE),
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut h = Harness::new(Some(opening), 120);
    let mut rng = Rng(0x5eed_cafe_1234_5678);
    let mut immutable: BTreeMap<u32, (u16, Option<u32>, u16)> = BTreeMap::new();
    let mut verdicts: BTreeMap<u32, BTreeSet<&'static str>> = BTreeMap::new();
    let mut bond_seen_terminal: BTreeMap<(u32, Option<u32>, u32), BondStatus> = BTreeMap::new();
    let mut penalty_hwm: BTreeMap<u32, (bool, u32, u32)> = BTreeMap::new();
    for i in 0..7u32 {
        let p = h.place(i);
        immutable.insert(i, (p.depth, p.voucher, p.branch));
    }

    // Law 5 sentinel account: untouched by contract forever.
    let bystander = person_who(199);
    let bystander_start = h.bal(bystander);

    let mut next_id: u32 = 10;
    let mut open_cases: Vec<(u32, Id, Ground, Option<Id>, bool)> = Vec::new();
    let mut pending_founders: Vec<(Id, Id)> = Vec::new();
    let mut judge_ms: u64 = h.ledger.now;
    let mut accepted = 0usize;
    let mut per_op = [0usize; 18];

    for step in 0..2_000usize {
        let n_places = h.tree().places as usize;
        let op = rng.below(18);
        let before = accepted;
        let orphans: Vec<u32> = (0..n_places as u32)
            .filter(|&i| {
                let p = h.place(i);
                p.guard.or(p.voucher).is_some_and(|b| {
                    let b = h.place(b);
                    b.state == PlaceStatus::Struck || b.complicit
                })
            })
            .collect();
        let left_places: Vec<u32> = (0..n_places as u32)
            .filter(|&i| h.place(i).state == PlaceStatus::Left)
            .collect();

        match op {
            0..=2 if n_places < 60 => {
                let v_id = rng.below(n_places) as u32;
                let v = h.place(v_id);
                let new_n = next_id;
                h.fund_account(v.who, 1_000_000_000_000);
                h.fund_account(person_who(new_n), 1_000_000_000_000);
                // Occasionally overpay `pays` slightly to fuzz surplus-bond accounting
                let extra = if rng.below(3) == 0 { 250u128 } else { 0u128 };
                let pays = h.quote_fee(v_id).map(|f| 3 * f + extra);
                if h.admit(v_id, new_n, pays) == "accepted" {
                    let pid = h.tree().places - 1;
                    let p = h.place(pid);
                    immutable.insert(pid, (p.depth, p.voucher, p.branch));
                    next_id += 1;
                    accepted += 1;
                }
            }
            3 => {
                let by = if rng.below(12) == 0 { 13 * EPOCH_MS } else { EPOCH_MS / 3 };
                h.set_time(h.ledger.now + by);
                if h.turn() == "accepted" {
                    accepted += 1;
                }
            }
            4 => {
                let pid = rng.below(n_places) as u32;
                if h.settle(pid) == "accepted" {
                    accepted += 1;
                }
            }
            5 => {
                if n_places > 7 {
                    let pid = 7 + rng.below(n_places - 7) as u32;
                    let p = h.place(pid);
                    if h.leave(pid, p.who) == "accepted" {
                        accepted += 1;
                    }
                }
            }
            6 => {
                let pid = if orphans.is_empty() || rng.below(4) == 0 {
                    rng.below(n_places) as u32
                } else {
                    orphans[rng.below(orphans.len())]
                };
                if h.mark(pid) == "accepted" {
                    accepted += 1;
                }
            }
            7 => {
                let pid = if orphans.is_empty() || rng.below(4) == 0 {
                    rng.below(n_places) as u32
                } else {
                    orphans[rng.below(orphans.len())]
                };
                let gid = rng.below(n_places) as u32;
                let g_who = h.place(gid).who;
                h.fund_account(g_who, 1_000_000_000);
                if h.adopt(pid, gid, None) == "accepted" {
                    accepted += 1;
                }
            }
            8 => {
                if n_places > 7 {
                    let pid = 7 + rng.below(n_places - 7) as u32;
                    let by = rng.below(n_places) as u32;
                    let payer = h.place(by).who;
                    h.fund_account(payer, 1_000_000_000);
                    let dep = 8 * h.cfg().base.low();
                    let g = if rng.below(4) == 0 { Ground::Name {} } else { Ground::Nobody {} };
                    let (code, cid) = h.challenge_named(pid, g.clone(), by, payer, dep);
                    if code == "accepted" {
                        open_cases.push((pid, cid, g, Some(payer), false));
                        accepted += 1;
                    }
                }
            }
            9 if !open_cases.is_empty() => {
                let idx = rng.below(open_cases.len());
                let (pid, cid, g, payer, appealed) = open_cases[idx].clone();
                if h.place(pid).case != Some(cid) {
                    open_cases.remove(idx);
                    continue;
                }
                let p = h.place(pid);
                let out_pick = rng.below(4);
                let outcome = match out_pick {
                    0 => VerdictOutcome::Stays,
                    1 => VerdictOutcome::Silent,
                    2 => VerdictOutcome::Answered,
                    _ => VerdictOutcome::Struck,
                };
                let voucher = match rng.below(3) {
                    0 => VoucherTag::Fair,
                    1 => VoucherTag::Careless,
                    _ => VoucherTag::Complicit,
                };
                let frivolous = matches!(outcome, VerdictOutcome::Stays) && rng.below(2) == 0;
                judge_ms = judge_ms.max(h.ledger.now);
                let v = ShownVerdict {
                    card: None,
                    place: pid,
                    round: if appealed { 2 } else { 1 },
                    ground: g,
                    new_key: None,
                    new_who: None,
                    final_ms: h.ledger.now,
                    outcome,
                    voucher,
                    frivolous,
                };
                let mut payees = vec![p.who];
                if let Some(py) = payer {
                    if py != p.who {
                        payees.push(py);
                    }
                }
                if h.apply_verdict(cid, &v, &h.judge.clone(), Some(judge_ms), payees) == "accepted" {
                    open_cases.remove(idx);
                    match outcome {
                        VerdictOutcome::Struck => { verdicts.entry(pid).or_default().insert("struck"); }
                        VerdictOutcome::Silent => { verdicts.entry(pid).or_default().insert("silent"); }
                        _ => {}
                    }
                    accepted += 1;
                }
            }
            10 => {
                let ic = id_of(121, step as u32);
                let payee = person_who(6);
                judge_ms = judge_ms.max(h.ledger.now);
                let sp = ShownPay { to: payee, case: ic, role: PayRole::Juror, amount: Amount::of(100) };
                let s = [show_pay(&h.judge, ic, payee, &sp, Some(judge_ms))];
                let code = h.submit(
                    person_who(0),
                    vec![person_who(0)],
                    vec![free(h.at, h.asset)],
                    vec![],
                    vec![h.ask_wish(&Wish::Pay { payee, case: ic }, vec![Pays { of: h.asset, to: payee }])],
                    &s,
                );
                if code == "accepted" {
                    accepted += 1;
                }
            }
            11 => {
                // `return` a Left place (or random place)
                let pid = if left_places.is_empty() {
                    rng.below(n_places) as u32
                } else {
                    left_places[rng.below(left_places.len())]
                };
                if h.return_place(pid) == "accepted" {
                    accepted += 1;
                }
            }
            12 => {
                let pid = rng.below(n_places) as u32;
                let cid = id_of(122, step as u32);
                judge_ms = judge_ms.max(h.ledger.now);
                let insp = ShownInspect { place: pid, ground: Ground::Nobody {}, issued_ms: h.ledger.now };
                let s = [show_inspect(&gov_judge(), cid, &insp, Some(judge_ms))];
                if h.ask_by(vec![person_who(0)], Wish::Inspect { case: cid }, &s) == "accepted" {
                    open_cases.push((pid, cid, Ground::Nobody {}, None, false));
                    accepted += 1;
                }
            }
            13 => {
                let pid = rng.below(n_places) as u32;
                let cid = id_of(123, step as u32);
                judge_ms = judge_ms.max(h.ledger.now);
                let (who, key) = (id_of(124, step as u32), id_of(125, step as u32));
                let v = ShownVerdict {
                    card: None,
                    place: pid,
                    round: 1,
                    ground: Ground::Nobody {},
                    new_key: Some(key),
                    new_who: Some(who),
                    final_ms: h.ledger.now,
                    outcome: VerdictOutcome::Answered,
                    voucher: VoucherTag::None,
                    frivolous: false,
                };
                let s = [show_verdict(&gov_judge(), cid, &v, Some(judge_ms))];
                if h.ask_by(vec![who, key], Wish::Rekey { place: pid, case: cid, key, who }, &s) == "accepted" {
                    accepted += 1;
                }
            }
            14 => {
                // Governance `decide` (names a founder up to 12 branches, or updates pool_most) + `found`
                if !pending_founders.is_empty() {
                    let (fw, fk) = pending_founders.remove(0);
                    if h.found(fw, fk) == "accepted" {
                        let pid = h.tree().places - 1;
                        let p = h.place(pid);
                        immutable.insert(pid, (p.depth, p.voucher, p.branch));
                        accepted += 1;
                    }
                } else if h.tree().next_branches < 12 {
                    let n_dec = h.tree().last_decision + 1;
                    let n = next_id;
                    judge_ms = judge_ms.max(h.ledger.now);
                    let d = ShownDecision {
                        what: DecisionWhat::Founder {
                            founder: FounderOpening { who: person_who(n), key: person_key(n), card: person_card(n) },
                        },
                        decided_ms: h.ledger.now - CONFIG_NOTICE_MS,
                    };
                    if h.decide_gov(n_dec, &d, &gov_judge(), Some(judge_ms)) == "accepted" {
                        pending_founders.push((person_who(n), person_key(n)));
                        next_id += 1;
                        accepted += 1;
                    }
                }
            }
            15 => {
                // `appeal` an open paid case
                if let Some(idx) = open_cases.iter().position(|(_, _, _, payer, app)| payer.is_some() && !*app) {
                    let (pid, cid, _, payer_opt, _) = open_cases[idx].clone();
                    let payer = payer_opt.unwrap();
                    h.fund_account(payer, 1_000_000_000);
                    judge_ms = judge_ms.max(h.ledger.now);
                    let first = ShownFirstDecision {
                        place: pid,
                        outcome: VerdictOutcome::Stays,
                        decided_ms: h.ledger.now,
                        frivolous: false,
                        appeal_until_ms: h.ledger.now + 14 * DAY_MS,
                    };
                    if h.appeal(cid, payer, 4 * h.cfg().base.low(), &first, &gov_judge(), Some(judge_ms)) == "accepted" {
                        open_cases[idx].4 = true;
                        accepted += 1;
                    }
                }
            }
            16 => {
                // `spill` pool excess to sink
                if h.spill() == "accepted" {
                    accepted += 1;
                }
            }
            _ => {
                // `expire` or `fund`
                if !open_cases.is_empty() && rng.below(2) == 0 {
                    let idx = rng.below(open_cases.len());
                    let (pid, cid, _, payer, _) = open_cases[idx].clone();
                    let payees: Vec<Pays> = payer.into_iter().map(|to| Pays { of: h.asset, to }).collect();
                    let from = if payees.is_empty() { vec![] } else { vec![free(h.at, h.asset)] };
                    let code = h.submit(
                        person_who(0),
                        vec![person_who(0)],
                        from,
                        vec![],
                        vec![h.ask_wish(&Wish::Expire { case: cid }, payees)],
                        &[],
                    );
                    if code == "accepted" {
                        open_cases.remove(idx);
                        accepted += 1;
                    } else if h.place(pid).case != Some(cid) {
                        open_cases.remove(idx);
                    }
                } else if h.fund_with(person_who(0), 50, 50) == "accepted" {
                    accepted += 1;
                }
            }
        }

        // Law 5: bystander account is never touched.
        assert_eq!(h.bal(bystander), bystander_start, "Law 5 violated at step {step}");
        per_op[op] += accepted - before;
        if step % 25 == 24 || step == 1_999 {
            assert_all_eight_laws(&h, &immutable, &verdicts, &mut bond_seen_terminal, &mut penalty_hwm);
        }
    }

    assert!(accepted >= 200, "fuzz run must exercise many accepted transitions (got {accepted})");
    assert!(per_op.iter().all(|&n| n > 0), "every kind of ask must be taken at least once: {per_op:?}");
    assert_all_eight_laws(&h, &immutable, &verdicts, &mut bond_seen_terminal, &mut penalty_hwm);
}
