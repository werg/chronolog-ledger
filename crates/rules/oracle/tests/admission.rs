//! End-to-end integration and 2,000-ask randomized invariant tests for `crates/contracts/admission`
//! running the compiled `admission.wasm` through the full 3-layer ledger (`rules` + `book` + `wasmi`),
//! covering every ask, every refusal in Design T §6.4 & §3.3.1, 16-field `ShownZk` (U-B), and all 7 laws.
mod common;

use admission::{
    case_key, challenge_case_id, challenge_purpose, challenge_scope, fresh_key, key_key, kid_key,
    layer_key, mark_key, paid_key, place_key, set_admitted_key, set_counted_key, set_tenured_key,
    who_key, BondStatus, CaseRecord, Challenger, Config, EndedState, FounderOpening, Ground, Judge,
    MoneyState, Opening, PayCaps, PayRole, Place, PlaceStatus, SetEntry, ShownConfigDecision,
    ShownInspect, ShownPay, ShownSucceedDecision, ShownVerdict, Sink, TreeState, VerdictOutcome,
    VoucherTag, Wish, ZkConfig, ALREADY_CONFIRMED, ALREADY_PAID, ALREADY_TAKEN, BAD_JUDGE,
    BAD_VERDICT, BAD_ZK, BASE_STEP_TOO_LARGE, CANNOT_ANSWER, CANNOT_CHALLENGE, CANNOT_LEAVE,
    CANNOT_REKEY, CANNOT_VOUCH, CAN_BE_FROZEN, CASE_MISMATCH, CONFIG_KEY, DEPOSIT_TOO_LOW, ENDED,
    ENDED_KEY, EPOCH_NOT_MOVED, EXPIRE_MS, IMPORTING, KEY_MISMATCH, KEY_TAKEN, MARK_USED,
    MONEY_KEY, NOTHING_TO_DO, NOTICE_TOO_SHORT, NOT_ALLOWED, NOT_COUNTED, NOT_FINAL, NOT_ORPHAN,
    NOT_READY, NOT_FOUND, NO_CASE, NO_PLACE, OLD_ZK_ROOT, PAY_OVER_CAP, POOL_SHORT, PRICE_EXCEEDED, STALE_ROOT,
    SUCCEED_NOTICE_MS, TOO_DEEP, TOO_EARLY, TOO_MANY_CHALLENGES, TREE_KEY, WHO_TAKEN, WRONG_SUM,
    ZK_DISABLED, ZK_NOT_ASKED,
};
use admission_rules::{
    bond_of, excess, fills, is_counted, is_seasoned, price, Ancestor, MAX_BASE,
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
const ASK_FUEL: u32 = 5_000;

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
        max_root_age_ms: EPOCH_MS,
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

fn show_judge_row<T: Cbor>(judge: &Judge, suffix: Vec<PathStep>, val: &T, through_ms: Option<u64>) -> ShownPart {
    let mut path = judge.prefix.clone();
    path.extend(suffix);
    ShownPart {
        of: judge.of.clone(),
        root: sha256(&encode(val)),
        through_ms,
        rows: vec![ShownEntryRow { path, taken: None, value: Some(encode(val).into()) }],
        zk: None,
    }
}

fn show_verdict(judge: &Judge, case: Id, v: &ShownVerdict, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "cases".into() }, PathStep::Bytes { value: case.as_slice().into() }],
        v,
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
fn show_config(judge: &Judge, decision: Id, d: &ShownConfigDecision, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "config".into() }, PathStep::Bytes { value: decision.as_slice().into() }],
        d,
        through_ms,
    )
}
fn show_succeed(judge: &Judge, decision: Id, d: &ShownSucceedDecision, through_ms: Option<u64>) -> ShownPart {
    show_judge_row(
        judge,
        vec![PathStep::Text { value: "succeed".into() }, PathStep::Bytes { value: decision.as_slice().into() }],
        d,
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
    at: Id,
    asset: Id,
    judge: Judge,
    begun_ms: u64,
    seq: u64,
}

impl Harness {
    fn new(opening_override: Option<Opening>, salt: u8) -> Self {
        let program = module("admission");
        let program_id = sha256(&program);
        let mut ledger = Ledger::new(std::slice::from_ref(&program));
        ledger.now = 1_000 * DAY_MS;
        let asset = gold();
        // Give generous balances to people 0..200.
        for i in 0..200u32 {
            let row = Balance { amount: Amount::from_u128(100_000_000_000_000u128) }.row().unwrap();
            ledger.is.state.book.insert((Topic::Account(person_who(i)), Table::Balances, asset.to_vec()), row);
        }
        let judge = gov_judge();
        let opening = opening_override.unwrap_or_else(|| Opening {
            zk: Some(default_zk_config()),
            pay: default_pay_caps(),
            base: Amount::from_u128(BASE),
            sink: Sink::Account { owner: sink_owner() },
            asset,
            judge: judge.clone(),
            epoch_ms: EPOCH_MS,
            founders: founders(7),
            pool_most: Amount::from_u128(POOL_MOST),
            predecessor: None,
            config_notice_ms: CONFIG_NOTICE_MS,
        });
        let first_bytes: Bytes = encode(&opening).into();
        let salt_id = [salt; 32];
        let at = account_id(&First { salt: salt_id, input: first_bytes.clone(), program: program_id });
        let begun_ms = ledger.now;
        let mut h = Self { ledger, program_id, at, asset, judge, begun_ms, seq: 1 };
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
        assert_eq!(code, "accepted", "fresh opening must succeed");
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

    fn ask_wish(&self, wish: &Wish, pays: Vec<Pays>, reads: Vec<StateKey>) -> Ask {
        Ask {
            at: self.at,
            fuel: ASK_FUEL,
            pays,
            first: None,
            input: Some(encode(wish).into()),
            reads,
            brings: None,
            program: self.program_id,
            max_gives: None,
            for_signers: None,
        }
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

    fn admit(&mut self, voucher: u32, n: u32, max_fee: Option<u128>) -> String {
        let v = self.place(voucher);
        let cfg = self.cfg();
        let money = self.money();
        let Some(fee) = self.quote_fee(voucher) else {
            let wish = Wish::Admit {
                max_fee: Amount::from_u128(max_fee.unwrap_or(u128::MAX)),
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
                vec![self.ask_wish(&wish, vec![], vec![])],
                &[],
            );
        };
        let bond = bond_of(fee).unwrap();
        let room = cfg.pool_most.low().saturating_sub(money.pool.low());
        let to_pool = fee.min(room);
        let to_sink = fee - to_pool;
        let to_contract = bond + to_pool;

        let mut gives = vec![Give {
            to: To::Account { owner: self.at },
            from: 0,
            owed: false,
            amount: Amount::from_u128(to_contract),
        }];
        if to_sink > 0 {
            let sink_to = match cfg.sink {
                Sink::Account { owner } => To::Account { owner },
                Sink::Destroy {} => To::Supply { unit: None, resource_id: self.asset },
            };
            gives.push(Give { to: sink_to, from: 0, owed: false, amount: Amount::from_u128(to_sink) });
        }
        let wish = Wish::Admit {
            max_fee: Amount::from_u128(max_fee.unwrap_or(fee)),
            key: person_key(n),
            who: person_who(n),
            voucher,
            card: person_card(n),
        };
        self.submit(
            v.who,
            vec![v.who, person_who(n), person_key(n)],
            vec![free(v.who, self.asset)],
            gives,
            vec![self.ask_wish(&wish, vec![], vec![])],
            &[],
        )
    }

    fn turn(&mut self) -> String {
        self.submit(
            person_who(0),
            vec![person_who(0)],
            vec![],
            vec![],
            vec![self.ask_wish(&Wish::Turn {}, vec![], vec![])],
            &[],
        )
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
            vec![self.ask_wish(&Wish::Settle { place }, pays, vec![])],
            &[],
        )
    }

    fn leave(&mut self, place: u32, signer: Id) -> String {
        self.submit(
            signer,
            vec![signer],
            vec![],
            vec![],
            vec![self.ask_wish(&Wish::Leave { place }, vec![], vec![])],
            &[],
        )
    }

    fn mark(&mut self, place: u32) -> String {
        self.submit(
            person_who(0),
            vec![person_who(0)],
            vec![],
            vec![],
            vec![self.ask_wish(&Wish::Mark { place }, vec![], vec![])],
            &[],
        )
    }

    fn adopt(&mut self, place: u32, guard: u32) -> String {
        let p = self.place(place);
        let g = self.place(guard);
        let bond = 2 * self.cfg().base.low();
        self.submit(
            g.who,
            vec![g.who, p.who],
            vec![free(g.who, self.asset)],
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(bond) }],
            vec![self.ask_wish(&Wish::Adopt { guard, place }, vec![], vec![])],
            &[],
        )
    }

    fn challenge_named(&mut self, place: u32, ground: Ground, by_place: u32, payer: Id, dep: u128) -> (String, Id) {
        let ch_who = self.place(by_place).who;
        let wish = Wish::Challenge {
            text: sha256(b"evidence text"),
            payer,
            place,
            ground,
            by: Challenger::Named { place: by_place },
            max_deposit: Amount::from_u128(dep),
        };
        let (code, tx) = self.submit_with_tx(
            payer,
            vec![payer, ch_who],
            vec![free(payer, self.asset)],
            vec![Give { to: To::Account { owner: self.at }, from: 0, owed: false, amount: Amount::from_u128(dep) }],
            vec![self.ask_wish(&wish, vec![], vec![])],
            &[],
        );
        (code, challenge_case_id(&tx, place))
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
            vec![self.ask_wish(&Wish::Verdict { case }, pays, vec![])],
            &shown,
        )
    }
}

#[test]
fn opening_and_refusals() {
    let h = Harness::new(None, 1);
    let tree = h.tree();
    assert_eq!(tree.places, 7);
    assert_eq!(tree.branches, 7);
    assert_eq!(tree.epoch, 0);
    assert_eq!(tree.x, admission_rules::Q);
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
    }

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

    let base_open = || Opening {
        zk: Some(default_zk_config()),
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(POOL_MOST),
        predecessor: None,
        config_notice_ms: CONFIG_NOTICE_MS,
    };

    // Asset that can be frozen -> CAN_BE_FROZEN
    let mut freezable_def = defined(99, who(0), MintedBy::Nobody);
    freezable_def.freezer = Some(who(0));
    assert!(book::ids::can_freeze(&freezable_def.id()));
    let mut o = base_open();
    o.asset = freezable_def.id();
    assert_eq!(try_open(o, 2), no(CAN_BE_FROZEN));

    // Too few founders (<7)
    let mut o = base_open();
    o.founders = founders(6);
    assert_eq!(try_open(o, 3), no(contract::MALFORMED));

    // Duplicate founder key
    let mut o = base_open();
    o.founders[1].key = o.founders[0].key;
    assert_eq!(try_open(o, 4), no(contract::MALFORMED));

    // Base == 0 and Base > MAX_BASE
    let mut o = base_open();
    o.base = Amount::ZERO;
    assert_eq!(try_open(o, 5), no(contract::MALFORMED));
    let mut o = base_open();
    o.base = Amount::from_u128(MAX_BASE + 1);
    assert_eq!(try_open(o, 6), no(contract::MALFORMED));

    // Judge = None
    let mut o = base_open();
    o.judge.of = ShownFrom::None {};
    assert_eq!(try_open(o, 7), no(contract::MALFORMED));

    // ZK config with two cohort bits -> refused
    let mut o = base_open();
    o.zk.as_mut().unwrap().counted_cohort_mask = 0b110;
    assert_eq!(try_open(o, 8), no(contract::MALFORMED));
}

#[test]
fn admit_refusals_recoup_and_sink_overflow() {
    // Use low pool_most (500) so first admission overflows half of fee (500) to sink!
    let opening = Opening {
        zk: None,
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(500),
        predecessor: None,
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut h = Harness::new(Some(opening), 10);

    // 1. Newcomer `who` didn't sign -> NOT_ALLOWED
    let wish = Wish::Admit {
        max_fee: Amount::from_u128(BASE),
        key: person_key(7),
        who: person_who(7),
        voucher: 0,
        card: person_card(7),
    };
    let code = h.submit(
        person_who(0),
        vec![person_who(0), person_key(7)], // missing person_who(7)
        vec![free(person_who(0), h.asset)],
        vec![
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_500) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(500) },
        ],
        vec![h.ask_wish(&wish, vec![], vec![])],
        &[],
    );
    assert_eq!(code, no(NOT_ALLOWED));

    // 2. Newcomer `key` didn't sign -> NOT_ALLOWED
    let code = h.submit(
        person_who(0),
        vec![person_who(0), person_who(7)], // missing person_key(7)
        vec![free(person_who(0), h.asset)],
        vec![
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_500) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(500) },
        ],
        vec![h.ask_wish(&wish, vec![], vec![])],
        &[],
    );
    assert_eq!(code, no(NOT_ALLOWED));

    // 3. `max_fee` one unit too low -> PRICE_EXCEEDED
    assert_eq!(h.admit(0, 7, Some(BASE - 1)), no(PRICE_EXCEEDED));

    // 4. Atomic recoup deal where admission is REFUSED (max_fee 1 unit too low): NOBODY pays anybody!
    let v_before = h.bal(person_who(0));
    let n_before = h.bal(person_who(7));
    let c_before = h.bal(h.at);
    let s_before = h.bal(sink_owner());
    let bad_recoup = Wish::Admit {
        max_fee: Amount::from_u128(BASE - 1),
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
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_500) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(500) },
        ],
        vec![h.ask_wish(&bad_recoup, vec![], vec![])],
        &[],
    );
    assert_eq!(code, no(PRICE_EXCEEDED));
    assert_eq!((h.bal(person_who(0)), h.bal(person_who(7)), h.bal(h.at), h.bal(sink_owner())), (v_before, n_before, c_before, s_before));

    // 5. Valid atomic recoup deal: newcomer pays voucher `BASE`, voucher pays contract 2500 + sink 500
    let ok_recoup = Wish::Admit {
        max_fee: Amount::from_u128(BASE),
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
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_500) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(500) },
        ],
        vec![h.ask_wish(&ok_recoup, vec![], vec![])],
        &[],
    );
    assert_eq!(code, "accepted");
    assert_eq!(h.bal(person_who(7)), n_before - BASE);
    assert_eq!(h.bal(person_who(0)), v_before - 3 * BASE + BASE);
    assert_eq!(h.bal(h.at), 2_500);
    assert_eq!(h.bal(sink_owner()), 500);
    assert_eq!(h.money().pool.low(), 500);
    assert_eq!(h.money().bonds.low(), 2_000);
    assert_eq!(h.place(0).size, 2);
    assert_eq!(h.place(0).open, 1);
    assert!(h.has_row(&kid_key(0, 7)));
    assert!(h.has_row(&set_admitted_key(&person_key(7))));
    assert!(!h.has_row(&set_counted_key(&person_key(7))));

    // 6. Duplicate `key` or `who` -> KEY_TAKEN / WHO_TAKEN
    let dup_key = Wish::Admit {
        max_fee: Amount::from_u128(BASE * 10),
        key: person_key(7),
        who: person_who(8),
        voucher: 1,
        card: person_card(8),
    };
    let code = h.submit(
        person_who(1),
        vec![person_who(1), person_who(8), person_key(7)],
        vec![free(person_who(1), h.asset)],
        vec![
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_000) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(1_000) },
        ],
        vec![h.ask_wish(&dup_key, vec![], vec![])],
        &[],
    );
    assert_eq!(code, no(KEY_TAKEN));

    let dup_who = Wish::Admit {
        max_fee: Amount::from_u128(BASE * 10),
        key: person_key(8),
        who: person_who(7),
        voucher: 1,
        card: person_card(8),
    };
    let code = h.submit(
        person_who(1),
        vec![person_who(1), person_who(7), person_key(8)],
        vec![free(person_who(1), h.asset)],
        vec![
            Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2_000) },
            Give { to: To::Account { owner: sink_owner() }, from: 0, owed: false, amount: Amount::from_u128(1_000) },
        ],
        vec![h.ask_wish(&dup_who, vec![], vec![])],
        &[],
    );
    assert_eq!(code, no(WHO_TAKEN));

    // 7. Voucher isn't seasoned at epoch 0 or epoch 1 -> CANNOT_VOUCH; succeeds at epoch 2!
    assert_eq!(h.admit(7, 8, None), no(CANNOT_VOUCH));
    h.set_epoch(1);
    assert_eq!(h.admit(7, 8, None), no(CANNOT_VOUCH));
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.place(8).depth, 3);
    assert_eq!(h.place(0).size, 3);
    assert_eq!(h.place(7).size, 2);

    // 8. Sink::Destroy burns overflow directly to supply
    let burn_opening = Opening {
        zk: None,
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Destroy {},
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::ZERO,
        predecessor: None,
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut hb = Harness::new(Some(burn_opening), 11);
    assert_eq!(hb.admit(0, 7, None), "accepted");
    assert_eq!(hb.money().pool.low(), 0);
    assert_eq!(hb.money().bonds.low(), 2 * BASE);
    assert_eq!(hb.bal(hb.at), 2 * BASE);
}

#[test]
fn turn_and_too_deep_chain() {
    let mut h = Harness::new(None, 20);
    // Epoch hasn't moved -> EPOCH_NOT_MOVED
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));
    // Backward clock -> EPOCH_NOT_MOVED
    h.set_time(h.begun_ms - 1);
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));
    // Advance 1 epoch -> turn succeeds
    h.set_epoch(1);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.tree().epoch, 1);
    assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));

    // Build a bare chain down from founder 0, turning 2 epochs between each so each is seasoned.
    // On a young tree (x = 1), excess exceeds 40*Q at depth 9 (E >= 7.569) -> TOO_DEEP!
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
            // Attempting admission must be refused with TOO_DEEP!
            let wish = Wish::Admit {
                max_fee: Amount::from_u128(u128::MAX),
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
                vec![h.ask_wish(&wish, vec![], vec![])],
                &[],
            );
            assert_eq!(code, no(TOO_DEEP));
            hit_too_deep = true;
            break;
        }
        let fee = price(h.cfg().base.low(), e).unwrap();
        h.fund_account(v.who, fee * 4 + 1_000_000);
        assert_eq!(h.admit(parent, next_person, Some(fee)), "accepted");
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
    // Epoch 0: nothing to do yet
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));

    // Epoch 1: enters `counted`, not `tenured`, bond still held
    h.set_epoch(1);
    assert_eq!(h.settle(7), "accepted");
    assert!(h.has_row(&set_counted_key(&person_key(7))));
    assert!(!h.has_row(&set_tenured_key(&person_key(7))));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));

    // A moment (1 ms) before epoch 13: still epoch 12 -> NOTHING_TO_DO, bond NOT released
    h.set_time(h.begun_ms + 13 * EPOCH_MS - 1);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // Open a case on place 7 before epoch 13: at epoch 13 bond MUST NOT be released while case is open!
    let (code, case_id) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    h.set_epoch(13);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // Verdict `silent` closes the case and starts silence at epoch 13: bond STILL NOT released during silence!
    let v_silent = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Silent,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(case_id, &v_silent, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Dormant);
    assert_eq!(h.place(7).silent_since, Some(13));
    assert!(!h.has_row(&set_counted_key(&person_key(7))));

    // At epoch 20 (bond is 20 epochs old, silence only 7 epochs): bond NOT released!
    h.set_epoch(20);
    assert_eq!(h.settle(7), no(NOTHING_TO_DO));
    assert_eq!(h.place(7).bond_state, BondStatus::Held);

    // At epoch 26 (13 epochs of silence): `settle` lapses place 7 and forfeits bond to pool!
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
    assert_eq!(h.bal(person_who(0)), v_bal_before); // voucher got nothing back

    // Lapsed place 7 answers in a case -> Live again, re-enters size & layer, NO new bond, immediately counted & tenured by age (§3.3.1 rule 2)!
    let (code, case_ans) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let v_ans = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(case_ans, &v_ans, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Live);
    assert_eq!(h.place(7).bond_state, BondStatus::Slashed);
    assert_eq!(h.place(0).open, 0);
    assert_eq!(h.place(0).size, 2);
    assert!(h.has_row(&set_counted_key(&person_key(7))));
    assert!(h.has_row(&set_tenured_key(&person_key(7))));

    // Normal bond release at epoch 39 (admitted at 26) -> released ONCE, second settle -> NOTHING_TO_DO
    assert_eq!(h.admit(1, 8, None), "accepted");
    h.set_epoch(39);
    let b1_before = h.bal(person_who(1));
    assert_eq!(h.settle(8), "accepted");
    assert_eq!(h.place(8).bond_state, BondStatus::Back);
    assert_eq!(h.place(1).open, 0);
    assert_eq!(h.bal(person_who(1)), b1_before + 2 * BASE);
    assert!(h.has_row(&set_tenured_key(&person_key(8))));
    // Released twice -> refused NOTHING_TO_DO
    assert_eq!(h.settle(8), no(NOTHING_TO_DO));
    assert_eq!(h.bal(person_who(1)), b1_before + 2 * BASE);

    // Bond NOT released 13 epochs after admission when adopted later; released 13 epochs after adoption!
    h.set_epoch(40);
    assert_eq!(h.admit(2, 9, None), "accepted"); // admitted at 40
    h.set_epoch(42);
    assert_eq!(h.admit(9, 10, None), "accepted"); // place 10 under 9, admitted at 42
    // Strike place 9 at epoch 43 -> place 10 is orphan
    let (code, c9) = h.challenge_named(9, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let v9 = ShownVerdict {
        card: None,
        place: 9,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c9, &v9, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    // Place 10 adopted by Founder 3 at epoch 47 (5 epochs after admission!)
    h.set_epoch(47);
    assert_eq!(h.adopt(10, 3), "accepted");
    assert_eq!(h.place(10).bond_epoch, 47);
    assert_eq!(h.place(10).guard, Some(3));
    assert_eq!(h.place(3).open, 1);
    assert_eq!(h.place(9).open, 0); // old struck voucher's bond was slashed to pool during adopt!
    // At epoch 55 (13 epochs after admission 42, only 8 after adoption 47): bond MUST NOT release!
    h.set_epoch(55);
    assert_eq!(h.settle(10), no(NOTHING_TO_DO));
    assert_eq!(h.place(10).bond_state, BondStatus::Held);
    // At epoch 60 (13 epochs after adoption 47): bond releases to guard 3!
    h.set_epoch(60);
    let b3_before = h.bal(person_who(3));
    assert_eq!(h.settle(10), "accepted");
    assert_eq!(h.place(10).bond_state, BondStatus::Back);
    assert_eq!(h.place(3).open, 0);
    assert_eq!(h.bal(person_who(3)), b3_before + 2 * BASE);
}

#[test]
fn settle_slashing_complicit_voucher_bond_rule_7() {
    let mut h = Harness::new(None, 31);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    assert_eq!(h.place(7).open, 2);
    let bond8 = h.place(8).bond.low();

    // Challenge place 8 -> struck with voucher 7 `complicit`!
    // Voucher 7's own bond (2000 under Founder 0) is half-slashed (1000 to pool, 1000 stays Held, Founder 0 open stays 1)!
    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let v8 = ShownVerdict {
        card: None,
        place: 8,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Complicit,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    let pool_before = h.money().pool.low();
    assert_eq!(h.apply_verdict(c8, &v8, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    assert!(h.place(7).complicit);
    assert_eq!(h.place(7).bond.low(), BASE); // half of 2*BASE remains Held
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.place(0).open, 1); // half-slashed bond still counts in open (§3.3.1 rule 1)
    assert_eq!(h.place(7).open, 1); // place 9's bond still open until mark/settle
    assert_eq!(h.money().pool.low(), pool_before + (bond8 - bond8 / 2) + BASE); // pool share of 8's bond + half of 7's bond

    // Advance to epoch 15 (past place 9's bond maturity): `settle(9)` MUST slash place 9's bond to pool
    // and NEVER pay it back to complicit voucher 7 (§3.3.1 rule 7)!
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
fn leave_silence_re_admission_and_rules_3_3_1() {
    let mut h = Harness::new(None, 40);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(1);
    assert_eq!(h.settle(7), "accepted");

    // Wrong signer cannot leave
    assert_eq!(h.leave(7, person_who(1)), no(NOT_ALLOWED));

    // Open case blocks leave
    let (code, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));

    // Dormant blocks leave (§3.3.1 rule 5)
    let v_silent = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Silent,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c7, &v_silent, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Dormant);
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));

    // Answer back to Live, then leave cleanly
    let (code, c7b) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let v_ans = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c7b, &v_ans, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");
    assert_eq!(h.leave(7, person_who(7)), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Left);
    assert_eq!(h.place(7).bond_state, BondStatus::Held);
    assert_eq!(h.place(0).open, 1); // bond still counts in open (§3.3.1 rule 3)
    assert_eq!(h.place(0).size, 1); // left leaves size immediately
    assert!(!h.has_row(&who_key(&person_who(7))));
    assert!(!h.has_row(&key_key(&person_key(7))));
    assert!(!h.has_row(&set_admitted_key(&person_key(7))));
    // Leaving twice refused
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));

    // Re-admit with the SAME `who` and `key` under Founder 1 (becomes place 8)! (§3.3.1 rule 4)
    assert_eq!(h.admit(1, 7, None), "accepted");
    assert_eq!(h.tree().places, 9);
    assert_eq!(h.get_row::<u32>(&who_key(&person_who(7))), Some(8));
    assert_eq!(h.get_row::<u32>(&key_key(&person_key(7))), Some(8));

    // Challenge OLD left place 7 while its bond is held:
    // 1. `answered` verdict on a Left place is REFUSED (§3.3.1 rule 4)
    let (code, c_left) = h.challenge_named(7, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    let v_ans_left = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c_left, &v_ans_left, &h.judge.clone(), Some(t_now), vec![person_who(2)]), no(CANNOT_ANSWER));

    // 2. `rekey` on a Left place is REFUSED (§3.3.1 rule 4)
    let v_rekey_left = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: Some(person_key(99)),
        new_who: Some(person_who(99)),
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Answered,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let rk_case = id_of(9, 1);
    let rk_shown = [show_verdict(&h.judge, rk_case, &v_rekey_left, Some(t_now))];
    let rk_wish = Wish::Rekey { place: 7, case: rk_case, key: person_key(99), who: person_who(99) };
    let code = h.submit(
        person_who(99),
        vec![person_who(99), person_key(99)],
        vec![],
        vec![],
        vec![h.ask_wish(&rk_wish, vec![], vec![])],
        &rk_shown,
    );
    assert_eq!(code, no(CANNOT_REKEY));

    // 3. `struck` verdict on old left place 7 slashes old bond, and DOES NOT TOUCH new place 8's who/key/sets!
    let v_strike_left = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(c_left, &v_strike_left, &h.judge.clone(), Some(t_now), vec![person_who(2)]), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Struck);
    assert_eq!(h.place(7).bond_state, BondStatus::Slashed);
    assert_eq!(h.place(0).open, 0);
    // Place 8 is COMPLETELY untouched!
    assert_eq!(h.place(8).state, PlaceStatus::Live);
    assert_eq!(h.get_row::<u32>(&who_key(&person_who(7))), Some(8));
    assert_eq!(h.get_row::<u32>(&key_key(&person_key(7))), Some(8));
    assert!(h.has_row(&set_admitted_key(&person_key(7))));

    // Left place silent -> 13 epochs later bond forfeited to pool (§3.3.1 rule 5), then challenge refused (§3.3.1 rule 3)!
    assert_eq!(h.admit(3, 15, None), "accepted"); // place 9
    assert_eq!(h.leave(9, person_who(15)), "accepted");
    let (code, c_ls) = h.challenge_named(9, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    let v_ls = ShownVerdict {
        card: None,
        place: 9,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Silent,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c_ls, &v_ls, &h.judge.clone(), Some(t_now), vec![person_who(2)]), "accepted");
    assert_eq!(h.place(9).state, PlaceStatus::Left);
    assert_eq!(h.place(9).silent_since, Some(1));
    h.set_epoch(14);
    let pool_before = h.money().pool.low();
    assert_eq!(h.settle(9), "accepted");
    assert_eq!(h.place(9).state, PlaceStatus::Left);
    assert_eq!(h.place(9).bond_state, BondStatus::Slashed);
    assert_eq!(h.money().pool.low(), pool_before + 2 * BASE);
    // Once bond isn't held, challenge of Left place is REFUSED (§3.3.1 rule 3)
    let (code, _) = h.challenge_named(9, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, no(CANNOT_CHALLENGE));
}

#[test]
fn mark_adopt_and_orphan_confirmation() {
    let mut h = Harness::new(None, 50);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    h.set_epoch(3);
    assert_eq!(h.settle(8), "accepted");
    assert_eq!(h.settle(9), "accepted");

    // Refused before voucher is struck/complicit, and on founders
    assert_eq!(h.mark(0), no(NOT_ORPHAN));
    assert_eq!(h.mark(8), no(NOT_ORPHAN));
    assert_eq!(h.adopt(8, 1), no(NOT_ORPHAN));

    // Strike place 7 -> children 8 and 9 become orphans (cannot vouch even before `mark`!)
    let (code, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let v7 = ShownVerdict {
        card: None,
        place: 7,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c7, &v7, &h.judge.clone(), Some(t_now), vec![person_who(1)]), "accepted");

    h.set_epoch(4); // 8 & 9 are seasoned, yet orphan -> CANNOT_VOUCH!
    assert_eq!(h.admit(8, 20, None), no(CANNOT_VOUCH));

    // `mark(8)` marks orphan, drops counted, slashes 8's bond whole to pool (zero reward)
    let pool_before = h.money().pool.low();
    let bond8 = h.place(8).bond.low();
    assert_eq!(h.mark(8), "accepted");
    assert!(h.place(8).orphan);
    assert_eq!(h.place(8).bond_state, BondStatus::Slashed);
    assert!(!h.has_row(&set_counted_key(&person_key(8))));
    assert_eq!(h.money().pool.low(), pool_before + bond8);
    // Second `mark(8)` refused
    assert_eq!(h.mark(8), no(NOTHING_TO_DO));

    // Confirm orphan 8 via `stays` verdict (inspection) -> `confirmed = true`, subsequent `mark` & `adopt` refused!
    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    let v8 = ShownVerdict {
        card: None,
        place: 8,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Stays,
        voucher: VoucherTag::None,
        frivolous: false,
    };
    let t_now = h.ledger.now;
    assert_eq!(h.apply_verdict(c8, &v8, &h.judge.clone(), Some(t_now), vec![person_who(2)]), "accepted");
    assert!(!h.place(8).orphan);
    assert!(h.place(8).confirmed);
    assert!(h.has_row(&set_counted_key(&person_key(8))));
    assert_eq!(h.mark(8), no(ALREADY_CONFIRMED));
    assert_eq!(h.adopt(8, 1), no(NOT_ORPHAN));

    // Confirm orphan 9 via `adopt` (guard who can't vouch -> refused; valid guard -> accepted)
    assert_eq!(h.adopt(9, 9), no(contract::MALFORMED));
    assert_eq!(h.adopt(9, 1), "accepted");
    assert_eq!(h.place(9).guard, Some(1));
    assert!(!h.place(9).orphan);
    assert_eq!(h.mark(9), no(NOT_ORPHAN)); // current poster is live Founder 1
}

#[test]
fn verdicts_refusals_double_cooling_off_and_struck_account_still_pays() {
    let mut h = Harness::new(None, 60);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.admit(1, 8, None), "accepted");
    assert_eq!(h.admit(2, 9, None), "accepted");
    assert_eq!(h.admit(3, 10, None), "accepted");

    // Uncounted newcomer 7 cannot challenge at epoch 0 -> NOT_COUNTED
    let (code, _) = h.challenge_named(8, Ground::Nobody {}, 7, person_who(7), 2 * BASE);
    assert_eq!(code, no(NOT_COUNTED));

    // Max 3 open challenges per counted challenger -> 4th refused with TOO_MANY_CHALLENGES
    let (c1, cid1) = h.challenge_named(7, Ground::Name {}, 0, person_who(0), 2 * BASE);
    let (c2, cid2) = h.challenge_named(8, Ground::Taken {}, 0, person_who(0), 2 * BASE);
    let (c3, cid3) = h.challenge_named(9, Ground::Double { other: 7 }, 0, person_who(0), 2 * BASE);
    assert_eq!((c1.as_str(), c2.as_str(), c3.as_str()), ("accepted", "accepted", "accepted"));
    let (c4, _) = h.challenge_named(10, Ground::Nobody {}, 0, person_who(0), 2 * BASE);
    assert_eq!(c4, no(TOO_MANY_CHALLENGES));

    // Verdict refusals on cid1:
    let t_now = h.ledger.now;
    let v_ok = ShownVerdict {
        card: Some(id_of(99, 7)),
        place: 7,
        round: 1,
        ground: Ground::Name {},
        new_key: None,
        new_who: None,
        final_ms: t_now,
        outcome: VerdictOutcome::Stays,
        voucher: VoucherTag::None,
        frivolous: true,
    };
    // 1. Another source -> BAD_JUDGE
    assert_eq!(h.apply_verdict(cid1, &v_ok, &other_judge(), Some(t_now), vec![person_who(7)]), no(BAD_JUDGE));
    // 2. Not final (through_ms = None) -> NOT_FINAL
    assert_eq!(h.apply_verdict(cid1, &v_ok, &h.judge.clone(), None, vec![person_who(7)]), no(NOT_FINAL));
    // 3. Before final_ms -> NOT_FINAL
    let mut v_future = v_ok.clone();
    v_future.final_ms = t_now + 1;
    assert_eq!(h.apply_verdict(cid1, &v_future, &h.judge.clone(), Some(t_now), vec![person_who(7)]), no(NOT_FINAL));
    // 4. Earlier root (through_ms < opened_ms) -> STALE_ROOT
    assert_eq!(h.apply_verdict(cid1, &v_ok, &h.judge.clone(), Some(t_now - 1), vec![person_who(7)]), no(STALE_ROOT));
    // 5. Wrong place -> CASE_MISMATCH
    let mut v_wrong = v_ok.clone();
    v_wrong.place = 8;
    assert_eq!(h.apply_verdict(cid1, &v_wrong, &h.judge.clone(), Some(t_now), vec![person_who(7)]), no(CASE_MISMATCH));
    // 6. Wrong ground -> CASE_MISMATCH
    let mut v_wrong_g = v_ok.clone();
    v_wrong_g.ground = Ground::Taken {};
    assert_eq!(h.apply_verdict(cid1, &v_wrong_g, &h.judge.clone(), Some(t_now), vec![person_who(7)]), no(CASE_MISMATCH));

    // Apply frivolous `stays` + `name` card update at t_now + 1000 (advances judge_through_ms!)
    let b7_before = h.bal(person_who(7));
    assert_eq!(h.apply_verdict(cid1, &v_ok, &h.judge.clone(), Some(t_now + 1_000), vec![person_who(7)]), "accepted");
    assert_eq!(h.place(7).card, id_of(99, 7));
    assert_eq!(h.bal(person_who(7)), b7_before + BASE); // half of 2*BASE frivolous deposit

    // 7. Used twice -> ALREADY_TAKEN
    assert_eq!(h.apply_verdict(cid1, &v_ok, &h.judge.clone(), Some(t_now + 1_000), vec![person_who(7)]), no(ALREADY_TAKEN));

    // 8. Cooling-off: place 7 cleared -> 2b deposit refused (DEPOSIT_TOO_LOW), 8b accepted!
    let (code, _) = h.challenge_named(7, Ground::Nobody {}, 4, person_who(4), 2 * BASE);
    assert_eq!(code, no(DEPOSIT_TOO_LOW));
    let (code, _) = h.challenge_named(7, Ground::Nobody {}, 4, person_who(4), 8 * BASE);
    assert_eq!(code, "accepted");

    // 9. Earlier root than already seen judge_through_ms (t_now + 1000) -> STALE_ROOT!
    let v2 = ShownVerdict {
        card: None,
        place: 8,
        round: 1,
        ground: Ground::Taken {},
        new_key: None,
        new_who: None,
        final_ms: t_now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Careless,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(cid2, &v2, &h.judge.clone(), Some(t_now + 500), vec![person_who(0)]), no(STALE_ROOT));
    assert_eq!(h.apply_verdict(cid2, &v2, &h.judge.clone(), Some(t_now + 1_000), vec![person_who(0)]), "accepted");
    // Careless voucher 1 barred for 6 epochs!
    assert_eq!(h.place(1).barred_until, 6);
    assert_eq!(h.admit(1, 30, None), no(CANNOT_VOUCH));

    // 10. Struck person 8 STILL pays freely from their own account (Law 5, §8 T2)!
    let b8_before = h.bal(person_who(8));
    let b5_before = h.bal(person_who(5));
    let pay_code = h.submit(
        person_who(8),
        vec![person_who(8)],
        vec![free(person_who(8), h.asset)],
        vec![Give { to: To::Account { owner: person_who(5) }, from: 0, owed: false, amount: Amount::of(777) }],
        vec![],
        &[],
    );
    assert_eq!(pay_code, "accepted");
    assert_eq!(h.bal(person_who(8)), b8_before - 777);
    assert_eq!(h.bal(person_who(5)), b5_before + 777);

    // 11. Ground::Double verdict: place 9 (later) struck; place 7 (earlier) stays, barred & out of sets 13 epochs!
    let v3 = ShownVerdict {
        card: None,
        place: 9,
        round: 2,
        ground: Ground::Double { other: 7 },
        new_key: None,
        new_who: None,
        final_ms: t_now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    assert_eq!(h.apply_verdict(cid3, &v3, &h.judge.clone(), Some(t_now + 1_000), vec![person_who(0)]), "accepted");
    assert_eq!(h.place(9).state, PlaceStatus::Struck);
    assert_eq!(h.place(7).state, PlaceStatus::Live);
    assert_eq!(h.place(7).barred_until, 13);
    assert_eq!(h.place(7).penalized_until, 13);
    assert!(!h.has_row(&set_counted_key(&person_key(7))));

    // 12. No second reward when bond is already Back or Slashed (§3.3.1 rule 6)
    h.set_epoch(14);
    assert_eq!(h.settle(10), "accepted");
    assert_eq!(h.place(10).bond_state, BondStatus::Back);
    let (code, c10) = h.challenge_named(10, Ground::Nobody {}, 4, person_who(4), 2 * BASE);
    assert_eq!(code, "accepted");
    let b4_before = h.bal(person_who(4));
    let v10 = ShownVerdict {
        card: None,
        place: 10,
        round: 1,
        ground: Ground::Nobody {},
        new_key: None,
        new_who: None,
        final_ms: h.ledger.now,
        outcome: VerdictOutcome::Struck,
        voucher: VoucherTag::Fair,
        frivolous: false,
    };
    let t14 = h.ledger.now;
    assert_eq!(h.apply_verdict(c10, &v10, &h.judge.clone(), Some(t14), vec![person_who(4)]), "accepted");
    // Only the 2*BASE deposit came back — ZERO reward from already-returned bond!
    assert_eq!(h.bal(person_who(4)), b4_before + 2 * BASE);
}

#[test]
fn zk_challenge_16_fields_and_every_zk_refusal() {
    let mut h = Harness::new(None, 70);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.admit(1, 8, None), "accepted");
    assert_eq!(h.admit(2, 9, None), "accepted");

    let text = sha256(b"unnamed evidence");
    let payer = person_who(50);
    let now = h.ledger.now;
    let now_min = now / 60_000;
    let auth_of = ShownFrom::SelfDomain { domain_id: DomainId::new("authority").unwrap() };
    let seats_path = vec![PathStep::Text { value: "seats".into() }];

    let send_zk = |h: &mut Harness, place: u32, slot: u16, part: ShownPart| -> String {
        let wish = Wish::Challenge {
            text,
            payer,
            place,
            ground: Ground::Nobody {},
            by: Challenger::Zk { slot },
            max_deposit: Amount::from_u128(2 * BASE),
        };
        h.submit(
            payer,
            vec![payer],
            vec![free(payer, h.asset)],
            vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::from_u128(2 * BASE) }],
            vec![h.ask_wish(&wish, vec![], vec![])],
            &[part],
        )
    };

    let scope0 = challenge_scope(&h.at, 0, 0);
    let purpose7 = challenge_purpose(7, &Ground::Nobody {}, &text, &payer);
    let mark0 = id_of(70, 0);

    // 1. Two cohort bits -> BAD_ZK
    let bad_two_bits = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK | 1, now_min, ZK_NOT_ASKED, now_min - 10, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_two_bits), no(BAD_ZK));

    // 2. Another case's scope (wrong slot/epoch) -> BAD_ZK
    let wrong_scope = challenge_scope(&h.at, 0, 1);
    let bad_scope = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, wrong_scope, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_scope), no(BAD_ZK));

    // 3. Another case's purpose (for place 8 instead of 7) -> BAD_ZK
    let purpose8 = challenge_purpose(8, &Ground::Nobody {}, &text, &payer);
    let bad_purpose = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose8, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_purpose), no(BAD_ZK));

    // 4. Another anchor than `seats` -> BAD_ZK
    let bad_anchor = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", vec![PathStep::Text { value: "other".into() }], COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_anchor), no(BAD_ZK));

    // 5. Old root (> max_root_age_ms) -> OLD_ZK_ROOT
    let old_root = make_zk_part(auth_of.clone(), Some(now - EPOCH_MS - 1), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, old_root), no(OLD_ZK_ROOT));

    // 6. Invalid U-B field (`secretBeforeMinute > validAtMinute` while `< 0xffff_ffff`) -> BAD_ZK
    let bad_ub = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, now_min + 5, ZK_NOT_ASKED, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, bad_ub), no(BAD_ZK));

    // 7. Slot >= 3 -> TOO_MANY_CHALLENGES
    let bad_slot = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, challenge_scope(&h.at, 0, 3), purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 3, bad_slot), no(TOO_MANY_CHALLENGES));

    // 8. Valid 16-field `ShownZk` proof -> ACCEPTED!
    let good = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, now_min - 100, now_min - 50, scope0, purpose7, mark0);
    assert_eq!(send_zk(&mut h, 7, 0, good), "accepted");
    assert!(h.has_row(&mark_key(&mark0)));

    // 9. Reusing the SAME mark on place 8 -> MARK_USED!
    let reused = make_zk_part(auth_of.clone(), Some(now), "plonky3/v1", "lasting", seats_path.clone(), COUNTED_COHORT_MASK, now_min, ZK_NOT_ASKED, ZK_NOT_ASKED, scope0, purpose8, mark0);
    assert_eq!(send_zk(&mut h, 8, 0, reused), no(MARK_USED));

    // 10. Pruning mark in the same epoch -> TOO_EARLY; in next epoch -> accepted!
    let prune_code = h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::PruneMark { mark: mark0 }, vec![], vec![])], &[]);
    assert_eq!(prune_code, no(TOO_EARLY));
    h.set_epoch(1);
    let prune_code = h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::PruneMark { mark: mark0 }, vec![], vec![])], &[]);
    assert_eq!(prune_code, "accepted");
    assert!(!h.has_row(&mark_key(&mark0)));

    // 11. When ZK is disabled in opening -> ZK_DISABLED
    let no_zk_open = Opening {
        zk: None,
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: gold(),
        judge: gov_judge(),
        epoch_ms: EPOCH_MS,
        founders: founders(7),
        pool_most: Amount::from_u128(POOL_MOST),
        predecessor: None,
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let mut h2 = Harness::new(Some(no_zk_open), 71);
    assert_eq!(h2.admit(0, 7, None), "accepted");
    let now2 = h2.ledger.now;
    let part2 = make_zk_part(auth_of, Some(now2), "plonky3/v1", "lasting", seats_path, COUNTED_COHORT_MASK, now2 / 60_000, ZK_NOT_ASKED, ZK_NOT_ASKED, challenge_scope(&h2.at, 0, 0), purpose7, id_of(70, 9));
    assert_eq!(send_zk(&mut h2, 7, 0, part2), no(ZK_DISABLED));
}

#[test]
fn inspect_pay_pool_short_fund_and_expire() {
    let mut h = Harness::new(None, 80);
    assert_eq!(h.admit(0, 7, None), "accepted"); // pool = 1000, bonds = 2000

    // 1. `inspect` opens deposit-free case from `judge`; refuses wrong source & duplicate
    let icase = id_of(80, 1);
    let insp = ShownInspect { place: 7, ground: Ground::Nobody {}, issued_ms: h.ledger.now };
    let t0 = h.ledger.now;
    let bad_s = [show_inspect(&other_judge(), icase, &insp, Some(t0))];
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Inspect { case: icase }, vec![], vec![])], &bad_s),
        no(BAD_JUDGE)
    );
    let ok_s = [show_inspect(&h.judge, icase, &insp, Some(t0))];
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Inspect { case: icase }, vec![], vec![])], &ok_s),
        "accepted"
    );
    assert_eq!(h.place(7).case, Some(icase));
    assert_eq!(h.money().deposits.low(), 0);
    // Duplicate inspect refused
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Inspect { case: icase }, vec![], vec![])], &ok_s),
        no(ALREADY_TAKEN)
    );

    // 2. `pay`: cap exceeded -> PAY_OVER_CAP; valid pay -> accepted; paid twice -> ALREADY_PAID
    let payee = person_who(5);
    let over_pay = ShownPay { to: payee, case: icase, role: PayRole::Inspector, amount: Amount::of(501) };
    let over_s = [show_pay(&h.judge, icase, payee, &over_pay, Some(t0))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }], vec![])],
            &over_s,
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
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }], vec![])],
            &p1_s,
        ),
        "accepted"
    );
    assert_eq!(h.bal(payee), b5 + 500);
    assert_eq!(h.money().pool.low(), 500);
    assert!(h.has_row(&paid_key(&icase, &payee)));
    // Second pay for same (case, to) -> ALREADY_PAID
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee, case: icase }, vec![Pays { of: h.asset, to: payee }], vec![])],
            &p1_s,
        ),
        no(ALREADY_PAID)
    );

    // Drain remaining 500 from pool
    let p2 = ShownPay { to: person_who(6), case: icase, role: PayRole::Inspector, amount: Amount::of(500) };
    let p2_s = [show_pay(&h.judge, icase, person_who(6), &p2, Some(t0))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(6), case: icase }, vec![Pays { of: h.asset, to: person_who(6) }], vec![])],
            &p2_s,
        ),
        "accepted"
    );
    assert_eq!(h.money().pool.low(), 0);
    assert_eq!(h.money().bonds.low(), 2 * BASE);
    assert_eq!(h.bal(h.at), 2 * BASE); // contract STILL holds 2000 in bonds!

    // 3. Pool is short -> POOL_SHORT and leaves bonds completely untouched!
    let p3 = ShownPay { to: person_who(4), case: icase, role: PayRole::Juror, amount: Amount::of(200) };
    let p3_s = [show_pay(&h.judge, icase, person_who(4), &p3, Some(t0))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(4), case: icase }, vec![Pays { of: h.asset, to: person_who(4) }], vec![])],
            &p3_s,
        ),
        no(POOL_SHORT)
    );
    assert_eq!(h.money().bonds.low(), 2 * BASE);
    assert_eq!(h.bal(h.at), 2 * BASE);

    // 4. `fund` adds 200 to pool -> now `pay` succeeds!
    let fund_code = h.submit(
        person_who(0),
        vec![person_who(0)],
        vec![free(person_who(0), h.asset)],
        vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::of(200) }],
        vec![h.ask_wish(&Wish::Fund { amount: Amount::of(200) }, vec![], vec![])],
        &[],
    );
    assert_eq!(fund_code, "accepted");
    assert_eq!(h.money().pool.low(), 200);
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Pay { payee: person_who(4), case: icase }, vec![Pays { of: h.asset, to: person_who(4) }], vec![])],
            &p3_s,
        ),
        "accepted"
    );

    // 5. `expire` on a named challenge: refused 1 ms before 26 weeks, succeeds at 26 weeks returning deposit!
    assert_eq!(h.admit(1, 8, None), "accepted");
    let (code, c8) = h.challenge_named(8, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(code, "accepted");
    let opened = h.ledger.now;
    h.set_time(opened + EXPIRE_MS - 1);
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Expire { case: c8 }, vec![Pays { of: h.asset, to: person_who(2) }], vec![])],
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
            vec![h.ask_wish(&Wish::Expire { case: c8 }, vec![Pays { of: h.asset, to: person_who(2) }], vec![])],
            &[],
        ),
        "accepted"
    );
    assert_eq!(h.bal(person_who(2)), b2 + 2 * BASE);
    assert_eq!(h.place(8).case, None);
    assert_eq!(h.place(2).open_challenges, 0);
}

#[test]
fn rekey_and_config_decisions() {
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

    // Wrong outcome (`stays` instead of `answered`) -> BAD_VERDICT
    let mut v_stays_rk = v_rk.clone();
    v_stays_rk.outcome = VerdictOutcome::Stays;
    let s_bad_out = [show_verdict(&h.judge, id_of(90, 2), &v_stays_rk, Some(t1))];
    let bad_out_wish = Wish::Rekey { place: 7, case: id_of(90, 2), key: new_key, who: new_who };
    assert_eq!(
        h.submit(new_who, vec![new_who, new_key], vec![], vec![], vec![h.ask_wish(&bad_out_wish, vec![], vec![])], &s_bad_out),
        no(BAD_VERDICT)
    );

    // Wrong keys -> KEY_MISMATCH
    let bad_wish = Wish::Rekey { place: 7, case: rk_case, key: person_key(101), who: new_who };
    assert_eq!(
        h.submit(new_who, vec![new_who, person_key(101)], vec![], vec![], vec![h.ask_wish(&bad_wish, vec![], vec![])], &s_rk),
        no(KEY_MISMATCH)
    );
    // Missing signature -> NOT_ALLOWED
    let ok_wish = Wish::Rekey { place: 7, case: rk_case, key: new_key, who: new_who };
    assert_eq!(
        h.submit(new_who, vec![new_who], vec![], vec![], vec![h.ask_wish(&ok_wish, vec![], vec![])], &s_rk),
        no(NOT_ALLOWED)
    );
    // Valid rekey -> accepted, old keys dropped, new keys & sets installed!
    assert_eq!(
        h.submit(new_who, vec![new_who, new_key], vec![], vec![], vec![h.ask_wish(&ok_wish, vec![], vec![])], &s_rk),
        "accepted"
    );
    assert_eq!(h.place(7).who, new_who);
    assert_eq!(h.place(7).key, new_key);
    assert!(!h.has_row(&who_key(&person_who(7))));
    assert!(!h.has_row(&key_key(&person_key(7))));
    assert!(!h.has_row(&set_counted_key(&person_key(7))));
    assert_eq!(h.get_row::<u32>(&who_key(&new_who)), Some(7));
    assert_eq!(h.get_row::<u32>(&key_key(&new_key)), Some(7));
    assert!(h.has_row(&set_counted_key(&new_key)));
    // Replaying same rekey verdict -> ALREADY_TAKEN
    assert_eq!(
        h.submit(new_who, vec![new_who, new_key], vec![], vec![], vec![h.ask_wish(&ok_wish, vec![], vec![])], &s_rk),
        no(ALREADY_TAKEN)
    );

    // 2. `config` decisions: refusals and valid base change + add_founder
    let dec = |n: u32| id_of(91, n);
    let run_cfg = |h: &mut Harness, id: Id, d: &ShownConfigDecision, judge: &Judge, through_ms: Option<u64>| -> String {
        let s = [show_config(judge, id, d, through_ms)];
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Config { decision: id }, vec![], vec![])], &s)
    };

    let base_dec = |decided_ms, ready_at_ms, base_opt: Option<u128>| ShownConfigDecision {
        zk: None,
        pay: None,
        base: base_opt.map(Amount::from_u128),
        sink: None,
        judge: None,
        clear_zk: false,
        pool_most: None,
        decided_ms,
        ready_at_ms,
        add_founder: None,
        config_notice_ms: None,
    };

    // Notice too short -> NOTICE_TOO_SHORT
    let d_short = base_dec(t1, t1 + CONFIG_NOTICE_MS - 1, Some(BASE * 2));
    assert_eq!(run_cfg(&mut h, dec(1), &d_short, &gov_judge(), Some(t1 + CONFIG_NOTICE_MS)), no(NOTICE_TOO_SHORT));
    // Notice not over yet -> NOT_READY
    let d_wait = base_dec(t1, t1 + CONFIG_NOTICE_MS, Some(BASE * 2));
    assert_eq!(run_cfg(&mut h, dec(2), &d_wait, &gov_judge(), Some(t1 + CONFIG_NOTICE_MS)), no(NOT_READY));

    h.set_time(t1 + CONFIG_NOTICE_MS);
    let t_ready = h.ledger.now;
    // Base to 0 -> BASE_STEP_TOO_LARGE
    assert_eq!(run_cfg(&mut h, dec(3), &base_dec(t1, t_ready, Some(0)), &gov_judge(), Some(t_ready)), no(BASE_STEP_TOO_LARGE));
    // Base > 2x -> BASE_STEP_TOO_LARGE
    assert_eq!(run_cfg(&mut h, dec(4), &base_dec(t1, t_ready, Some(BASE * 2 + 1)), &gov_judge(), Some(t_ready)), no(BASE_STEP_TOO_LARGE));
    // Base < 1/2x -> BASE_STEP_TOO_LARGE
    assert_eq!(run_cfg(&mut h, dec(5), &base_dec(t1, t_ready, Some(BASE / 2 - 1)), &gov_judge(), Some(t_ready)), no(BASE_STEP_TOO_LARGE));
    // Valid 2x move + add_founder (place 8, branch 7)
    let mut d_ok = base_dec(t1, t_ready, Some(BASE * 2));
    d_ok.add_founder = Some(FounderOpening { who: person_who(110), key: person_key(110), card: person_card(110) });
    assert_eq!(run_cfg(&mut h, dec(6), &d_ok, &gov_judge(), Some(t_ready)), "accepted");
    assert_eq!(h.cfg().base.low(), BASE * 2);
    // Second 2x move in the SAME epoch (trying to reach 4x) -> BASE_STEP_TOO_LARGE!
    assert_eq!(run_cfg(&mut h, dec(7), &base_dec(t1, t_ready, Some(BASE * 4)), &gov_judge(), Some(t_ready)), no(BASE_STEP_TOO_LARGE));

    // Added founder is counted immediately, NOT tenured until 13 epochs later, and R grows at next epoch (§1.2)!
    assert_eq!(h.tree().branches, 7);
    assert_eq!(h.tree().next_branches, 8);
    assert!(h.has_row(&set_counted_key(&person_key(110))));
    assert!(!h.has_row(&set_tenured_key(&person_key(110))));
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted");
    assert_eq!(h.tree().branches, 8);
    h.set_epoch(14);
    assert_eq!(h.settle(8), "accepted");
    assert!(h.has_row(&set_tenured_key(&person_key(110))));
}

#[test]
fn succeed_and_import_16_at_a_time() {
    let mut h = Harness::new(None, 100);
    assert_eq!(h.admit(0, 7, None), "accepted");
    assert_eq!(h.admit(1, 8, None), "accepted");
    let expected_total = h.money().total().unwrap();
    assert_eq!(expected_total, 6 * BASE);

    // Prepare successor contract id (predecessor = Some(h.at)) BEFORE calling `succeed`!
    let next_opening = Opening {
        zk: Some(default_zk_config()),
        pay: default_pay_caps(),
        base: Amount::from_u128(BASE),
        sink: Sink::Account { owner: sink_owner() },
        asset: h.asset,
        judge: h.judge.clone(),
        epoch_ms: EPOCH_MS,
        founders: vec![],
        pool_most: Amount::from_u128(POOL_MOST),
        predecessor: Some(h.at),
        config_notice_ms: CONFIG_NOTICE_MS,
    };
    let next_first: Bytes = encode(&next_opening).into();
    let next_salt = [101u8; 32];
    let next_id = account_id(&First { salt: next_salt, input: next_first.clone(), program: h.program_id });

    let dec = id_of(100, 1);
    let t0 = h.ledger.now;

    // 1. Notice under 14 days -> NOTICE_TOO_SHORT
    let d_short = ShownSucceedDecision {
        next: next_id,
        total: Some(Amount::from_u128(expected_total)),
        decided_ms: t0,
        ready_at_ms: t0 + SUCCEED_NOTICE_MS - 1,
    };
    let s_short = [show_succeed(&h.judge, dec, &d_short, Some(t0 + SUCCEED_NOTICE_MS))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Succeed { next: next_id, total: Amount::from_u128(expected_total), decision: dec }, vec![Pays { of: h.asset, to: next_id }], vec![])],
            &s_short,
        ),
        no(NOTICE_TOO_SHORT)
    );

    // 2. Before notice is over -> NOT_READY
    let d_ok = ShownSucceedDecision {
        next: next_id,
        total: Some(Amount::from_u128(expected_total)),
        decided_ms: t0,
        ready_at_ms: t0 + SUCCEED_NOTICE_MS,
    };
    let s_ok = [show_succeed(&h.judge, dec, &d_ok, Some(t0 + SUCCEED_NOTICE_MS))];
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Succeed { next: next_id, total: Amount::from_u128(expected_total), decision: dec }, vec![Pays { of: h.asset, to: next_id }], vec![])],
            &s_ok,
        ),
        no(NOT_READY)
    );

    h.set_time(t0 + SUCCEED_NOTICE_MS);
    // 3. Wrong sum -> WRONG_SUM
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Succeed { next: next_id, total: Amount::from_u128(expected_total - 1), decision: dec }, vec![Pays { of: h.asset, to: next_id }], vec![])],
            &s_ok,
        ),
        no(WRONG_SUM)
    );

    // 4. Valid `succeed` pays bonds + deposits + pool to `next_id` and ends old contract!
    assert_eq!(
        h.submit(
            person_who(0),
            vec![person_who(0)],
            vec![free(h.at, h.asset)],
            vec![],
            vec![h.ask_wish(&Wish::Succeed { next: next_id, total: Amount::from_u128(expected_total), decision: dec }, vec![Pays { of: h.asset, to: next_id }], vec![])],
            &s_ok,
        ),
        "accepted"
    );
    assert_eq!(h.bal(h.at), 0);
    assert_eq!(h.bal(next_id), expected_total);
    assert_eq!(h.get_row::<EndedState>(ENDED_KEY).unwrap().next, next_id);

    // Old contract refuses all further asks with ENDED
    assert_eq!(h.turn(), no(ENDED));

    // 5. Successor `next_id` begins by reading old ended/tree/money/config and keeping `expected_total`!
    let begin_reads = vec![
        StateKey { at: h.at, key: bytes(ENDED_KEY) },
        StateKey { at: h.at, key: bytes(TREE_KEY) },
        StateKey { at: h.at, key: bytes(MONEY_KEY) },
        StateKey { at: h.at, key: bytes(CONFIG_KEY) },
    ];
    let next_begin = Ask {
        at: next_id,
        fuel: ASK_FUEL,
        pays: vec![],
        first: Some(Begins { salt: next_salt, input: next_first }),
        input: None,
        reads: begin_reads,
        brings: None,
        program: h.program_id,
        max_gives: None,
        for_signers: None,
    };
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![free(next_id, h.asset)], vec![], vec![next_begin], &[]),
        "accepted"
    );

    // Collect all non-meta state keys of old contract and import 16 at a time into `next_id`!
    let old_id = h.at;
    let all_keys: Vec<Vec<u8>> = h
        .ledger
        .is
        .state
        .book
        .keys()
        .filter(|(t, tab, _)| *t == Topic::State(old_id) && *tab == Table::State)
        .map(|(_, _, k)| k.clone())
        .filter(|k| k.as_slice() != CONFIG_KEY && k.as_slice() != TREE_KEY && k.as_slice() != MONEY_KEY && k.as_slice() != ENDED_KEY)
        .collect();
    assert!(all_keys.len() > 16, "must exercise multi-batch 16-at-a-time import");
    assert_eq!(all_keys.len() as u32, h.tree().rows, "tree.rows must match exact non-meta row count");

    h.at = next_id;
    // Normal ask while importing -> IMPORTING
    assert_eq!(h.turn(), no(IMPORTING));
    // Early finish_import -> NOT_READY
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::FinishImport {}, vec![], vec![])], &[]),
        no(NOT_READY)
    );

    // Import ONLY all `place/*` rows first: `finishImport` MUST STILL fail with NOT_READY!
    let place_keys: Vec<Vec<u8>> = all_keys.iter().filter(|k| k.starts_with(b"place/")).cloned().collect();
    let other_keys: Vec<Vec<u8>> = all_keys.iter().filter(|k| !k.starts_with(b"place/")).cloned().collect();
    for chunk in place_keys.chunks(16) {
        let reads: Vec<StateKey> = chunk.iter().map(|k| StateKey { at: old_id, key: k.as_slice().into() }).collect();
        let keys: Vec<Rc<[u8]>> = chunk.iter().map(|k| k.as_slice().into()).collect();
        assert_eq!(
            h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Import { keys }, vec![], reads)], &[]),
            "accepted"
        );
    }
    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::FinishImport {}, vec![], vec![])], &[]),
        no(NOT_READY)
    );

    // Import all remaining non-meta rows 16 at a time, then finishImport succeeds!
    for chunk in other_keys.chunks(16) {
        let reads: Vec<StateKey> = chunk.iter().map(|k| StateKey { at: old_id, key: k.as_slice().into() }).collect();
        let keys: Vec<Rc<[u8]>> = chunk.iter().map(|k| k.as_slice().into()).collect();
        assert_eq!(
            h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::Import { keys }, vec![], reads)], &[]),
            "accepted"
        );
    }

    assert_eq!(
        h.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![h.ask_wish(&Wish::FinishImport {}, vec![], vec![])], &[]),
        "accepted"
    );

    // Successor is now live: mature bonds from old contract settle seamlessly out of `next_id`!
    h.set_epoch(13);
    let b0 = h.bal(person_who(0));
    assert_eq!(h.settle(7), "accepted");
    assert_eq!(h.bal(person_who(0)), b0 + 2 * BASE);
    assert_eq!(h.place(7).bond_state, BondStatus::Back);
}

impl Harness {
    /// One ask that moves no money, signed by `signers`.
    fn ask_by(&mut self, signers: Vec<Id>, wish: Wish, shown: &[ShownPart]) -> String {
        let once = signers[0];
        let ask = self.ask_wish(&wish, vec![], vec![]);
        self.submit(once, signers, vec![], vec![], vec![ask], shown)
    }

    fn patch_row<T: Cbor>(&mut self, key: &[u8], value: &T) {
        self.ledger.is.state.book.insert((Topic::State(self.at), Table::State, key.to_vec()), encode(value));
    }

    /// A verdict of now on an open case, from the judge. Both the payer and the challenged person may be paid.
    fn decide(&mut self, case: Id, place: u32, outcome: VerdictOutcome, voucher: VoucherTag, payees: Vec<Id>) -> String {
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

    fn opening_after(&self, epoch_ms: u64) -> Opening {
        Opening {
            zk: Some(default_zk_config()),
            pay: default_pay_caps(),
            base: Amount::from_u128(BASE),
            sink: Sink::Account { owner: sink_owner() },
            asset: self.asset,
            judge: gov_judge(),
            epoch_ms,
            founders: vec![],
            pool_most: Amount::from_u128(POOL_MOST),
            predecessor: Some(self.at),
            config_notice_ms: CONFIG_NOTICE_MS,
        }
    }

    /// `succeed`, the successor's `begin`, every row imported, `finishImport`. The harness then speaks to the successor.
    fn hand_over(&mut self, epoch_ms: u64, salt: u8) {
        let first: Bytes = encode(&self.opening_after(epoch_ms)).into();
        let salt_id = [salt; 32];
        let next = account_id(&First { salt: salt_id, input: first.clone(), program: self.program_id });
        let old = self.at;
        let total = self.money().total().unwrap();
        let decision = id_of(200, u32::from(salt));
        let t0 = self.ledger.now;
        let d = ShownSucceedDecision { next, total: None, decided_ms: t0, ready_at_ms: t0 + SUCCEED_NOTICE_MS };
        let shown = [show_succeed(&gov_judge(), decision, &d, Some(t0 + SUCCEED_NOTICE_MS))];
        self.set_time(t0 + SUCCEED_NOTICE_MS);
        let wish = Wish::Succeed { next, total: Amount::from_u128(total), decision };
        let ask = self.ask_wish(&wish, vec![Pays { of: self.asset, to: next }], vec![]);
        let code = self.submit(person_who(0), vec![person_who(0)], vec![free(old, self.asset)], vec![], vec![ask], &shown);
        assert_eq!(code, "accepted");
        let keys: Vec<Vec<u8>> = self
            .ledger
            .is
            .state
            .book
            .keys()
            .filter(|(t, tab, _)| *t == Topic::State(old) && *tab == Table::State)
            .map(|(_, _, k)| k.clone())
            .filter(|k| ![CONFIG_KEY, TREE_KEY, MONEY_KEY, ENDED_KEY].contains(&k.as_slice()))
            .collect();
        let begin = Ask {
            at: next,
            fuel: ASK_FUEL,
            pays: vec![],
            first: Some(Begins { salt: salt_id, input: first }),
            input: None,
            reads: [ENDED_KEY, TREE_KEY, MONEY_KEY, CONFIG_KEY].iter().map(|k| StateKey { at: old, key: bytes(k) }).collect(),
            brings: None,
            program: self.program_id,
            max_gives: None,
            for_signers: None,
        };
        let code = self.submit(person_who(0), vec![person_who(0)], vec![free(next, self.asset)], vec![], vec![begin], &[]);
        assert_eq!(code, "accepted");
        self.at = next;
        for chunk in keys.chunks(16) {
            let reads = chunk.iter().map(|k| StateKey { at: old, key: k.as_slice().into() }).collect();
            let wish = Wish::Import { keys: chunk.iter().map(|k| k.as_slice().into()).collect() };
            let ask = self.ask_wish(&wish, vec![], reads);
            assert_eq!(self.submit(person_who(0), vec![person_who(0)], vec![], vec![], vec![ask], &[]), "accepted");
        }
        assert_eq!(self.ask_by(vec![person_who(0)], Wish::FinishImport {}, &[]), "accepted");
    }
}

#[test]
fn vouching_depth_leave_challenge_and_adopt_refusals() {
    let mut h = Harness::new(None, 110);
    assert_eq!(h.admit(0, 7, None), "accepted");

    // The voucher didn't sign -> NOT_ALLOWED
    let wish = Wish::Admit { max_fee: Amount::from_u128(BASE), key: person_key(8), who: person_who(8), voucher: 0, card: person_card(8) };
    assert_eq!(h.ask_by(vec![person_who(8), person_key(8)], wish, &[]), no(NOT_ALLOWED));

    // The named challenger, and the payer, have to sign the challenge
    let challenge = |payer: Id, by: u32, place: u32| Wish::Challenge {
        text: sha256(b"t"),
        payer,
        place,
        ground: Ground::Nobody {},
        by: Challenger::Named { place: by },
        max_deposit: Amount::from_u128(8 * BASE),
    };
    assert_eq!(h.ask_by(vec![person_who(5)], challenge(person_who(5), 1, 7), &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_who(1)], challenge(person_who(5), 1, 7), &[]), no(NOT_ALLOWED));

    // A voucher with an open case may not vouch, and the place can't be challenged again
    let (code, c0) = h.challenge_named(0, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    assert_eq!(h.admit(0, 8, None), no(CANNOT_VOUCH));
    assert_eq!(h.challenge_named(0, Ground::Nobody {}, 2, person_who(2), 2 * BASE).0, no(CANNOT_CHALLENGE));

    // Nor may a dormant or a left one
    assert_eq!(h.decide(c0, 0, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.admit(0, 8, None), no(CANNOT_VOUCH));
    assert_eq!(h.leave(2, person_who(2)), "accepted");
    assert_eq!(h.admit(2, 8, None), no(CANNOT_VOUCH));

    // A struck place can't leave or be challenged again
    let (_, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(h.decide(c7, 7, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");
    assert_eq!(h.leave(7, person_who(7)), no(CANNOT_LEAVE));
    assert_eq!(h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 8 * BASE).0, no(CANNOT_CHALLENGE));

    // Depth 32 is the last one. The frontier and the voucher's depth are set so that the price is the base price and only the depth rule decides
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
    assert_eq!(h.admit(1, 9, None), "accepted"); // not seasoned
    let (_, c7) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(h.decide(c7, 7, VerdictOutcome::Struck, VoucherTag::Fair, vec![person_who(1)]), "accepted");

    assert_eq!(h.adopt(8, 9), no(CANNOT_VOUCH));
    assert_eq!(h.ask_by(vec![person_who(8)], Wish::Adopt { guard: 1, place: 8 }, &[]), no(NOT_ALLOWED));
    assert_eq!(h.ask_by(vec![person_who(1)], Wish::Adopt { guard: 1, place: 8 }, &[]), no(NOT_ALLOWED));
}

#[test]
fn what_is_not_there_and_who_is_not_the_judge() {
    let mut h = Harness::new(None, 112);
    let anybody = vec![person_who(0)];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Settle { place: 999 }, &[]), no(NO_PLACE));
    assert_eq!(h.ask_by(anybody.clone(), Wish::Verdict { case: id_of(112, 1) }, &[]), no(NO_CASE));
    assert_eq!(h.ask_by(anybody.clone(), Wish::Expire { case: id_of(112, 1) }, &[]), no(NO_CASE));

    let now = h.ledger.now;
    let decision = id_of(112, 2);
    let config = ShownConfigDecision {
        zk: None,
        pay: None,
        base: None,
        sink: None,
        judge: None,
        clear_zk: true,
        pool_most: None,
        decided_ms: now - CONFIG_NOTICE_MS,
        ready_at_ms: now,
        add_founder: None,
        config_notice_ms: None,
    };
    // A row of the judge, but of another decision
    let other = [show_config(&gov_judge(), id_of(112, 3), &config, Some(now))];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Config { decision }, &other), no(NOT_FOUND));
    let forged = [show_config(&other_judge(), decision, &config, Some(now))];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Config { decision }, &forged), no(BAD_JUDGE));

    let payee = person_who(5);
    let pay = ShownPay { to: payee, case: decision, role: PayRole::Juror, amount: Amount::of(1) };
    let forged = [show_pay(&other_judge(), decision, payee, &pay, Some(now))];
    assert_eq!(h.ask_by(anybody.clone(), Wish::Pay { payee, case: decision }, &forged), no(BAD_JUDGE));

    let succeed = ShownSucceedDecision { next: decision, total: None, decided_ms: now - SUCCEED_NOTICE_MS, ready_at_ms: now };
    let forged = [show_succeed(&other_judge(), decision, &succeed, Some(now))];
    let wish = Wish::Succeed { next: decision, total: Amount::ZERO, decision };
    assert_eq!(h.ask_by(anybody, wish, &forged), no(BAD_JUDGE));
}

#[test]
fn the_most_founders_there_can_be() {
    let mut h = Harness::new(None, 113);
    let mut opening = h.opening_after(EPOCH_MS);
    opening.predecessor = None;
    opening.founders = founders(64);
    let mut most = Harness::new(Some(opening), 114);
    assert_eq!(most.tree().branches, 64);
    assert_eq!(most.admit(63, 100, None), "accepted");
    most.set_epoch(2);
    assert_eq!(most.turn(), "accepted");
    assert_eq!(most.settle(64), "accepted");

    // A 65th can't be added
    let now = h.ledger.now;
    let mut tree = h.tree();
    tree.next_branches = 64;
    h.patch_row(TREE_KEY, &tree);
    let decision = id_of(113, 1);
    let config = ShownConfigDecision {
        zk: None,
        pay: None,
        base: None,
        sink: None,
        judge: None,
        clear_zk: false,
        pool_most: None,
        decided_ms: now - CONFIG_NOTICE_MS,
        ready_at_ms: now,
        add_founder: Some(FounderOpening { who: person_who(150), key: person_key(150), card: person_card(150) }),
        config_notice_ms: None,
    };
    let shown = [show_config(&gov_judge(), decision, &config, Some(now))];
    assert_eq!(h.ask_by(vec![person_who(0)], Wish::Config { decision }, &shown), no(TOO_DEEP));
}

#[test]
fn a_second_complicit_finding_takes_nothing_more_from_the_voucher_above() {
    let mut h = Harness::new(None, 115);
    assert_eq!(h.admit(0, 7, None), "accepted");
    h.set_epoch(2);
    assert_eq!(h.turn(), "accepted"); // so that the helper quotes by this epoch's tree, and gives exactly what is wanted
    assert_eq!(h.admit(7, 8, None), "accepted");
    assert_eq!(h.admit(7, 9, None), "accepted");
    let (_, c8) = h.challenge_named(8, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    let (_, c9) = h.challenge_named(9, Ground::Nobody {}, 2, person_who(2), 2 * BASE);
    assert_eq!(h.decide(c8, 8, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(1)]), "accepted");
    assert_eq!(h.place(7).bond.low(), BASE);
    assert_eq!(h.decide(c9, 9, VerdictOutcome::Struck, VoucherTag::Complicit, vec![person_who(2)]), "accepted");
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
    assert_eq!(h.decide(first, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    h.set_epoch(13);
    assert_eq!(h.settle(7), "accepted");
    assert_eq!(h.place(7).state, PlaceStatus::Lapsed);

    let (code, second) = h.challenge_named(7, Ground::Nobody {}, 1, person_who(1), 2 * BASE);
    assert_eq!(code, "accepted");
    let before = h.bal(person_who(1));
    assert_eq!(h.decide(second, 7, VerdictOutcome::Silent, VoucherTag::None, vec![person_who(1)]), "accepted");
    assert_eq!(h.bal(person_who(1)), before + 2 * BASE);
    let p = h.place(7);
    assert_eq!((p.state, p.case, p.silent_since), (PlaceStatus::Lapsed, None, None));
    assert_eq!(h.place(1).open_challenges, 0);
}

#[test]
fn a_successor_with_another_epoch_length_goes_on_from_the_same_number() {
    for (epoch_ms, salt) in [(DAY_MS, 117), (3 * EPOCH_MS, 119)] {
        let mut h = Harness::new(None, salt);
        assert_eq!(h.admit(0, 7, None), "accepted");
        h.set_epoch(5);
        assert_eq!(h.turn(), "accepted");
        h.hand_over(epoch_ms, salt + 1);
        // The 14 days of notice are over when the successor begins, but its first epoch is the one that the predecessor stood at
        let began = h.ledger.now;
        assert_eq!(h.turn(), no(EPOCH_NOT_MOVED));
        assert_eq!(h.tree().epoch, 5);
        // The bond of epoch 0 matures at epoch 13 and not a moment earlier: 8 new epochs on
        h.set_time(began + 8 * epoch_ms - 1);
        assert_eq!(h.settle(7), "accepted"); // counted and seasoned, the bond still held
        assert_eq!(h.place(7).bond_state, BondStatus::Held);
        assert_eq!(h.tree().epoch, 12);
        h.set_time(began + 8 * epoch_ms);
        assert_eq!(h.settle(7), "accepted");
        assert_eq!(h.place(7).bond_state, BondStatus::Back);
    }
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

/// Assert all 7 laws of §6.4 on `h` against tracked ghost history (`immutable`, `verdicts`, `bond_ends`).
fn assert_all_seven_laws(
    h: &Harness,
    immutable: &BTreeMap<u32, (u16, Option<u32>, u16)>,
    verdicts: &BTreeMap<u32, BTreeSet<&'static str>>,
    bond_seen_terminal: &mut BTreeMap<(u32, Option<u32>, u32), BondStatus>,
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
        // Track terminal bond states per (place, guard, bond_epoch): once Back or Slashed, never flips to the other!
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

    // Law 2: `size` equals exact filling places in subtree (self included); `open` equals held bonds posted;
    // and layer/<d> + fresh/<slot>/<d> equal exact seasoned/unseasoned filling counts!
    let mut expected_size = vec![0u32; places.len()];
    let mut expected_open = vec![0u32; places.len()];
    let r = tree.next_branches as usize;
    let mut expected_layer = vec![vec![0u32; r]; usize::from(tree.max_depth) + 1];
    let mut expected_fresh = vec![vec![vec![0u32; r]; usize::from(tree.max_depth) + 1]; 4];

    for (i, p) in places.iter().enumerate() {
        if fills(p.state.to_rules()) {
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

    // Law 3: one `who` and one `key` lead to one place that is not left or struck.
    let mut active_who: BTreeMap<Id, u32> = BTreeMap::new();
    let mut active_key: BTreeMap<Id, u32> = BTreeMap::new();
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        if !matches!(p.state, PlaceStatus::Left | PlaceStatus::Struck) {
            assert!(active_who.insert(p.who, pid).is_none(), "Law 3: duplicate active who");
            assert!(active_key.insert(p.key, pid).is_none(), "Law 3: duplicate active key");
            assert_eq!(h.get_row::<u32>(&who_key(&p.who)), Some(pid), "Law 3: missing who index");
            assert_eq!(h.get_row::<u32>(&key_key(&p.key)), Some(pid), "Law 3: missing key index");
        }
    }
    let mut non_meta_rows: u32 = 0;
    for ((topic, table, key), val) in &h.ledger.is.state.book {
        if *topic != Topic::State(h.at) || *table != Table::State {
            continue;
        }
        if key.as_slice() != CONFIG_KEY
            && key.as_slice() != TREE_KEY
            && key.as_slice() != MONEY_KEY
            && key.as_slice() != ENDED_KEY
        {
            non_meta_rows += 1;
        }
        if let Some(w) = key.strip_prefix(b"who/") {
            let wid: Id = w.try_into().unwrap();
            let pid: u32 = decode(val).unwrap();
            assert_eq!(active_who.get(&wid), Some(&pid), "Law 3: stale who row");
        } else if let Some(k) = key.strip_prefix(b"key/") {
            let kid: Id = k.try_into().unwrap();
            let pid: u32 = decode(val).unwrap();
            assert_eq!(active_key.get(&kid), Some(&pid), "Law 3: stale key row");
        } else if key.starts_with(b"sets/counted/") {
            // Law 4: every row in `sets/counted` belongs to a place that is live, old enough, not penalized, not marked orphan.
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
    assert_eq!(tree.rows, non_meta_rows, "exact non-meta row count mismatch");

    // Law 6: depth, voucher and branch of every place never change.
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        assert_eq!(
            immutable.get(&pid),
            Some(&(p.depth, p.voucher, p.branch)),
            "Law 6: depth/voucher/branch mutated at place {pid}"
        );
    }

    // Law 7: without a shown verdict nobody is struck, and no bond is slashed except by verdict or 13 epochs after `silent` verdict (or bad poster).
    for (i, p) in places.iter().enumerate() {
        let pid = i as u32;
        let seen = verdicts.get(&pid);
        if p.state == PlaceStatus::Struck {
            assert!(seen.is_some_and(|s| s.contains("struck")), "Law 7: place {pid} struck without verdict");
        }
        if p.bond_state == BondStatus::Slashed {
            let by_own_verdict = seen.is_some_and(|s| s.contains("struck") || s.contains("silent"));
            let by_poster = p
                .guard
                .or(p.voucher)
                .is_some_and(|poster_id| places[poster_id as usize].state == PlaceStatus::Struck || places[poster_id as usize].complicit);
            assert!(by_own_verdict || by_poster, "Law 7: bond of place {pid} slashed without verdict");
        }
    }
}

#[test]
fn random_2000_asks_preserve_all_seven_laws() {
    let mut h = Harness::new(None, 120);
    let mut rng = Rng(0x5eed_cafe_1234_5678);
    let mut immutable: BTreeMap<u32, (u16, Option<u32>, u16)> = BTreeMap::new();
    let mut verdicts: BTreeMap<u32, BTreeSet<&'static str>> = BTreeMap::new();
    let mut bond_seen_terminal: BTreeMap<(u32, Option<u32>, u32), BondStatus> = BTreeMap::new();
    for i in 0..7u32 {
        let p = h.place(i);
        immutable.insert(i, (p.depth, p.voucher, p.branch));
    }

    // Law 5 sentinel account: untouched by contract forever.
    let bystander = person_who(199);
    let bystander_start = h.bal(bystander);

    let mut next_id: u32 = 10;
    let mut open_cases: Vec<(u32, Id, Ground, Option<Id>)> = Vec::new();
    let mut judge_ms: u64 = h.ledger.now;
    let mut accepted = 0usize;
    let mut per_op = [0usize; 15];

    for step in 0..2_000usize {
        let n_places = h.tree().places as usize;
        let op = rng.below(15);
        let before = accepted;
        // Places that answer to a struck or complicit one, for `mark` and `adopt` to find
        let orphans: Vec<u32> = (0..n_places as u32)
            .filter(|&i| {
                let p = h.place(i);
                p.guard.or(p.voucher).is_some_and(|b| {
                    let b = h.place(b);
                    b.state == PlaceStatus::Struck || b.complicit
                })
            })
            .collect();
        match op {
            0..=2 if n_places < 60 => {
                // Admit under a random place
                let v_id = rng.below(n_places) as u32;
                let v = h.place(v_id);
                let new_n = next_id;
                h.fund_account(v.who, 1_000_000_000_000);
                h.fund_account(person_who(new_n), 1_000_000_000_000);
                if h.admit(v_id, new_n, Some(100_000_000_000)) == "accepted" {
                    let pid = h.tree().places - 1;
                    let p = h.place(pid);
                    immutable.insert(pid, (p.depth, p.voucher, p.branch));
                    next_id += 1;
                    accepted += 1;
                }
            }
            3 => {
                // Advance time by a third of an epoch, now and then by a year, and turn if that moved the epoch
                let by = if rng.below(12) == 0 { 13 * EPOCH_MS } else { EPOCH_MS / 3 };
                h.set_time(h.ledger.now + by);
                if h.turn() == "accepted" {
                    accepted += 1;
                }
            }
            4 => {
                // Settle a random place
                let pid = rng.below(n_places) as u32;
                if h.settle(pid) == "accepted" {
                    accepted += 1;
                }
            }
            5 => {
                // Leave a random non-founder place (keep some founders alive!)
                if n_places > 7 {
                    let pid = 7 + rng.below(n_places - 7) as u32;
                    let p = h.place(pid);
                    if h.leave(pid, p.who) == "accepted" {
                        accepted += 1;
                    }
                }
            }
            6 => {
                // Mark an orphan, or any place
                let pid = if orphans.is_empty() || rng.below(4) == 0 { rng.below(n_places) as u32 } else { orphans[rng.below(orphans.len())] };
                if h.mark(pid) == "accepted" {
                    accepted += 1;
                }
            }
            7 => {
                // Adopt an orphan, or any place, with a random guard
                let pid = if orphans.is_empty() || rng.below(4) == 0 { rng.below(n_places) as u32 } else { orphans[rng.below(orphans.len())] };
                let gid = rng.below(n_places) as u32;
                let g_who = h.place(gid).who;
                h.fund_account(g_who, 1_000_000_000);
                if h.adopt(pid, gid) == "accepted" {
                    accepted += 1;
                }
            }
            8 => {
                // Challenge (named) on a random non-founder place
                if n_places > 7 {
                    let pid = 7 + rng.below(n_places - 7) as u32;
                    let by = rng.below(n_places) as u32;
                    let payer = h.place(by).who;
                    h.fund_account(payer, 1_000_000_000);
                    let dep = 8 * h.cfg().base.low();
                    let g = if rng.below(4) == 0 { Ground::Name {} } else { Ground::Nobody {} };
                    let (code, cid) = h.challenge_named(pid, g.clone(), by, payer, dep);
                    if code == "accepted" {
                        open_cases.push((pid, cid, g, Some(payer)));
                        accepted += 1;
                    }
                }
            }
            9 if !open_cases.is_empty() => {
                // Resolve a random open case with a verdict (stays / silent / answered / struck)
                let idx = rng.below(open_cases.len());
                let (pid, cid, g, payer) = open_cases[idx].clone();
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
                    round: 1,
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
                let code = h.apply_verdict(cid, &v, &h.judge.clone(), Some(judge_ms), payees);
                if code == "accepted" {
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
                // Pay from pool (small amount)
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
                    vec![h.ask_wish(&Wish::Pay { payee, case: ic }, vec![Pays { of: h.asset, to: payee }], vec![])],
                    &s,
                );
                if code == "accepted" {
                    accepted += 1;
                }
            }
            12 => {
                // The judge draws a random place for inspection
                let pid = rng.below(n_places) as u32;
                let cid = id_of(122, step as u32);
                judge_ms = judge_ms.max(h.ledger.now);
                let insp = ShownInspect { place: pid, ground: Ground::Nobody {}, issued_ms: h.ledger.now };
                let s = [show_inspect(&gov_judge(), cid, &insp, Some(judge_ms))];
                if h.ask_by(vec![person_who(0)], Wish::Inspect { case: cid }, &s) == "accepted" {
                    open_cases.push((pid, cid, Ground::Nobody {}, None));
                    accepted += 1;
                }
            }
            13 => {
                // Recovery: new keys for a random place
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
            14 if h.tree().next_branches < 12 => {
                // Governance adds a founder
                let decision = id_of(126, step as u32);
                let n = next_id;
                judge_ms = judge_ms.max(h.ledger.now);
                let d = ShownConfigDecision {
                    zk: None,
                    pay: None,
                    base: None,
                    sink: None,
                    judge: None,
                    clear_zk: false,
                    pool_most: None,
                    decided_ms: h.ledger.now - CONFIG_NOTICE_MS,
                    ready_at_ms: h.ledger.now,
                    add_founder: Some(FounderOpening { who: person_who(n), key: person_key(n), card: person_card(n) }),
                    config_notice_ms: None,
                };
                let s = [show_config(&gov_judge(), decision, &d, Some(judge_ms))];
                if h.ask_by(vec![person_who(0)], Wish::Config { decision }, &s) == "accepted" {
                    let pid = h.tree().places - 1;
                    let p = h.place(pid);
                    immutable.insert(pid, (p.depth, p.voucher, p.branch));
                    next_id += 1;
                    accepted += 1;
                }
            }
            _ => {
                // Expire an open case if old enough, else fund pool slightly
                if !open_cases.is_empty() && rng.below(2) == 0 {
                    let idx = rng.below(open_cases.len());
                    let (pid, cid, _, payer) = open_cases[idx].clone();
                    let payees: Vec<Pays> = payer.into_iter().map(|to| Pays { of: h.asset, to }).collect();
                    let from = if payees.is_empty() { vec![] } else { vec![free(h.at, h.asset)] };
                    let code = h.submit(
                        person_who(0),
                        vec![person_who(0)],
                        from,
                        vec![],
                        vec![h.ask_wish(&Wish::Expire { case: cid }, payees, vec![])],
                        &[],
                    );
                    if code == "accepted" {
                        open_cases.remove(idx);
                        accepted += 1;
                    } else if h.place(pid).case != Some(cid) {
                        open_cases.remove(idx);
                    }
                } else {
                    let code = h.submit(
                        person_who(0),
                        vec![person_who(0)],
                        vec![free(person_who(0), h.asset)],
                        vec![Give { to: To::Account { owner: h.at }, from: 0, owed: false, amount: Amount::of(50) }],
                        vec![h.ask_wish(&Wish::Fund { amount: Amount::of(50) }, vec![], vec![])],
                        &[],
                    );
                    if code == "accepted" {
                        accepted += 1;
                    }
                }
            }
        }

        // Law 5: bystander account is never touched.
        assert_eq!(h.bal(bystander), bystander_start, "Law 5 violated at step {step}");
        per_op[op] += accepted - before;
        if step % 25 == 24 || step == 1_999 {
            assert_all_seven_laws(&h, &immutable, &verdicts, &mut bond_seen_terminal);
        }
    }

    assert!(accepted >= 200, "fuzz run must exercise many accepted transitions (got {accepted})");
    assert!(per_op.iter().all(|&n| n > 0), "every kind of ask must be taken at least once: {per_op:?}");
    assert_all_seven_laws(&h, &immutable, &verdicts, &mut bond_seen_terminal);
}
