//! What a program may not import, and on-log law-governed contract admission by L + 1 checker claims and fraud conviction (Spec 17 §5–§6).
mod common;
use common::*;
use ledger::admission::{
    admit_claim_type, admit_refute_type, AdmissionAct, AdmissionPolicy, AdmitClaimPayload, AdmitRefutePayload, CheckerClaim,
};
use ledger::cbor::Canonical;
use ledger::ids::{admit_commit, admitted_id};

#[test]
fn a_module_with_a_host_import_gets_no_answer() {
    // `(import "host" "0" (func))`, and nothing else
    let module = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x0a\x01\x04host\x010\0\0";
    assert!(wasmi::Module::new(&wasmi::Engine::default(), module).is_ok());
    assert_eq!(things::run(module, 1_000, b""), None);
}

#[test]
fn law_governed_contract_admission_and_conviction() {
    // Enrolled checkers: 10, 11, 12 with L = 1 -> needs L + 1 = 2 claims to admit or convict.
    let mut checkers = vec![who(10), who(11), who(12)];
    checkers.sort();
    let policy = AdmissionPolicy { liars: 1, checkers: checkers.clone() };
    let laws = sha256(b"pool-laws-v1");
    let proof = sha256(b"antt-image-proof-archive-v1");

    // `obedient` is told to say Answer::Yes, writing state slot 0 = b"ok".
    let yes = Answer::Yes {
        once: false,
        over: false,
        state: vec![Puts { at: 0, value: Some(bytes(b"ok")) }],
        takes: vec![],
        wants: vec![],
        becomes: None,
        laws: None,
    };
    let said = bytes(&encode(&yes));
    let program = module("obedient");
    let module_id = content_ref(&program);

    // Build ledger with admission policy configured.
    let mut ledger = Ledger::new(std::slice::from_ref(&program));
    let place_with_policy = {
        let mut p = place();
        let home = Map::new().bytes("logId", &[1; 32]).put("source", |out| out.push(0xf6)).text("domainId", "home");
        let checkable = Map::new().put("home", |out| home.write(out));
        let config = Map::new()
            .put("fees", |out| out.push(0xf6))
        .text("format", "chronolog-ledger/config/1")
            .number("maxFuel", 4_000_000)
            .text("programs", "open")
            .value("admission", &policy)
            .put("checkable", |out| checkable.write(out))
            .encode();
        p.config = config;
        p
    };
    let run_body = |l: &mut Ledger, by: &[u8], body: IntentBody, stmts: Vec<SignedStatement>| -> String {
        let tx = body.tx_id();
        let payload_sig = signed_payload(&body.log_id, &body.domain_id, &tx);
        let author = who(by[0]);
        let signatures = body
            .signers
            .iter()
            .map(|id| (*id != author).then(|| decode(&encode(&bytes(&sign(id, &payload_sig)))).unwrap()))
            .collect();
        let t = Transaction { intent: TransitionIntent { body, signatures }, statements: stmts };
        let raw = encode(&Payload { pays: None, evidence: vec![], transaction: encode(&t).into() });
        let fact = Fact { id: sha256(&raw), at_ms: l.now, author: Some(author.to_vec()), payload: raw, shown: vec![], right: None };
        let ran = l.world.run(l.at, &place_with_policy, &fact, false);
        if ran.code == "accepted" {
            l.at = ran.state;
        }
        l.now += 1_000;
        ran.code
    };
    let mut next_once = 1u8;
    let mut base = |signer: Id| {
        let o = next_once;
        next_once += 1;
        IntentBody {
            asks: vec![],
            log_id: place_with_policy.log,
            domain_id: DomainId::new(&place_with_policy.domain).unwrap(),
            once: Once { at: signer, id: [&[0xff; 4][..], &[o; 28]].concat().try_into().unwrap() },
            programs: vec![],
            shows: 0,
            admissions: vec![],
            freezes: Vec::new(),
            holders: Vec::new(),
            definitions: vec![],
            rows: vec![],
            takes: vec![],
            wants: vec![],
            statements: vec![],
            valid_from_ms: None,
            valid_until_ms: None, rules: None,
            signers: vec![signer],
        }
    };

    // 1. Invoking the contract with `laws` before admission MUST fail with `program:not_admitted`.
    let mut law_ask = ask(None, &program, &0u64, &[]);
    law_ask.input = said.clone();
    law_ask.laws = Some(laws);
    let mut create = base(who(ALICE));
    create.asks = vec![law_ask.clone()];
    assert_eq!(run_body(&mut ledger, &[ALICE], create, vec![]), "program:not_admitted");

    // 2. Non-checker cannot commit -> `admit:not_checker`.
    let marks = sha256(b"the run's marks");
    let mut bad_commit = base(who(ALICE));
    bad_commit.admissions = vec![AdmissionAct::Commit {
        laws,
        module: module_id,
        checker: who(ALICE),
        commitment: admit_commit(&laws, &module_id, &proof, &who(ALICE), &marks),
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], bad_commit, vec![]), "admit:not_checker");

    // 3. Reveal before commit -> `admit:uncommitted`; with only 1 claim (< L+1=2) -> `admit:too_few_claims`.
    let make_claim_stmt = |checker: Id, marks: Id| -> SignedStatement {
        let core = StatementCore {
            log_id: place_with_policy.log,
            type_id: admit_claim_type(),
            payload: Canonical::new(encode(&AdmitClaimPayload { laws, marks, proof, module: module_id, passed: true }).into()).unwrap(),
            signers: vec![checker],
            domain_id: DomainId::new(&place_with_policy.domain).unwrap(),
        };
        let sig = decode(&encode(&bytes(&sign(&checker, &core.digest())))).unwrap();
        SignedStatement { core, signatures: vec![sig] }
    };
    let s0 = make_claim_stmt(checkers[0], marks);
    let s1 = make_claim_stmt(checkers[1], marks);

    let mut too_few = base(who(ALICE));
    too_few.statements = vec![s0.core.digest()];
    too_few.admissions = vec![AdmissionAct::Admit {
        laws,
        proof,
        module: module_id,
        claims: vec![CheckerClaim { marks, checker: checkers[0], statement: s0.core.digest() }],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], too_few, vec![s0.clone()]), "admit:too_few_claims");

    let mut uncommitted = base(who(ALICE));
    uncommitted.statements = vec![s0.core.digest(), s1.core.digest()];
    uncommitted.admissions = vec![AdmissionAct::Admit {
        laws,
        proof,
        module: module_id,
        claims: vec![
            CheckerClaim { marks, checker: checkers[0], statement: s0.core.digest() },
            CheckerClaim { marks, checker: checkers[1], statement: s1.core.digest() },
        ],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], uncommitted.clone(), vec![s0.clone(), s1.clone()]), "admit:uncommitted");

    // 4. Phase 1: two enrolled checkers (L + 1 = 2) commit the marks of their run.
    let who_idx = |id: Id| -> u8 { [10u8, 11, 12].into_iter().find(|n| who(*n) == id).unwrap() };
    for checker in [checkers[0], checkers[1]] {
        let mut commit_tx = base(checker);
        commit_tx.admissions = vec![AdmissionAct::Commit {
            laws,
            module: module_id,
            checker,
            commitment: admit_commit(&laws, &module_id, &proof, &checker, &marks),
        }];
        assert_eq!(run_body(&mut ledger, &[who_idx(checker)], commit_tx, vec![]), "accepted");
    }
    // Duplicate commit refused with `admit:already_done`.
    let mut dup_commit = base(checkers[0]);
    dup_commit.admissions = vec![AdmissionAct::Commit {
        laws,
        module: module_id,
        checker: checkers[0],
        commitment: admit_commit(&laws, &module_id, &proof, &checkers[0], &marks),
    }];
    assert_eq!(run_body(&mut ledger, &[who_idx(checkers[0])], dup_commit, vec![]), "admit:already_done");

    // 5. Phase 2: reveal L + 1 claims -> permanently writes `admitted/<hash(laws, module)>`!
    let mut admit_tx = base(who(ALICE));
    admit_tx.statements = vec![s0.core.digest(), s1.core.digest()];
    admit_tx.admissions = vec![AdmissionAct::Admit {
        laws,
        proof,
        module: module_id,
        claims: vec![
            CheckerClaim { marks, checker: checkers[0], statement: s0.core.digest() },
            CheckerClaim { marks, checker: checkers[1], statement: s1.core.digest() },
        ],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], admit_tx, vec![s0.clone(), s1.clone()]), "accepted");
    assert!(ledger.world.row(ledger.at, &(Topic::Admitted(admitted_id(&laws, &module_id)), Table::Admitted, vec![])).is_some());

    // 6. Now creating & invoking the law-governed contract succeeds and writes state!
    let mut create_ok = base(who(ALICE));
    create_ok.asks = vec![law_ask.clone()];
    let thing = thing_id(&create_ok.tx_id(), 0);
    assert_eq!(run_body(&mut ledger, &[ALICE], create_ok, vec![]), "accepted");
    assert_eq!(ledger.world.row(ledger.at, &(Topic::Account(thing), Table::State, b"book".to_vec())).as_deref(), Some(b"ok".as_slice()));

    // Calling the existing thing with wrong laws fails with `ask:other_laws`.
    let mut wrong_laws = ask(Some(thing), &program, &0u64, &[]);
    wrong_laws.input = said.clone();
    wrong_laws.laws = None;
    let mut call_wrong = base(who(ALICE));
    call_wrong.asks = vec![wrong_laws];
    assert_eq!(run_body(&mut ledger, &[ALICE], call_wrong, vec![]), "ask:other_laws");

    // 7. Fraud conviction: L + 1 checkers sign `ADMIT_REFUTE` -> module permanently stopped (`program:convicted`).
    let refuters = vec![checkers[1], checkers[2]];
    let refute_core = StatementCore {
        log_id: place_with_policy.log,
        type_id: admit_refute_type(),
        payload: Canonical::new(encode(&AdmitRefutePayload { laws, proof, module: module_id, reason: "antt-image returned status 1".into() }).into()).unwrap(),
        signers: refuters.clone(),
        domain_id: DomainId::new(&place_with_policy.domain).unwrap(),
    };
    let refute_sigs = refuters.iter().map(|id| decode(&encode(&bytes(&sign(id, &refute_core.digest())))).unwrap()).collect();
    let refute_stmt = SignedStatement { core: refute_core.clone(), signatures: refute_sigs };

    let mut convict_tx = base(who(BOB));
    convict_tx.statements = vec![refute_core.digest()];
    convict_tx.admissions = vec![AdmissionAct::Convict { laws, module: module_id, refuters: refuters.clone(), statement: refute_core.digest() }];
    assert_eq!(run_body(&mut ledger, &[BOB], convict_tx, vec![refute_stmt.clone()]), "accepted");

    // Calling the convicted module now fails with `program:convicted`!
    let mut call_convicted = ask(Some(thing), &program, &0u64, &[]);
    call_convicted.input = said;
    call_convicted.laws = Some(laws);
    let mut after_convict = base(who(ALICE));
    after_convict.asks = vec![call_convicted];
    assert_eq!(run_body(&mut ledger, &[ALICE], after_convict, vec![]), "program:convicted");

    // Duplicate conviction fails with `admit:already_done`.
    let mut dup_convict = base(who(BOB));
    dup_convict.statements = vec![refute_core.digest()];
    dup_convict.admissions = vec![AdmissionAct::Convict { laws, module: module_id, refuters, statement: refute_core.digest() }];
    assert_eq!(run_body(&mut ledger, &[BOB], dup_convict, vec![refute_stmt]), "admit:already_done");
}
