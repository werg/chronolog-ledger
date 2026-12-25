//! End-to-end tests for:
//! 1. Rattle `answers`-ABI contract host adapter (`things::run` + ledger transitions).
//! 2. On-log law-governed contract admission by L + 1 checker claims & fraud conviction (Spec 17 §5–§6).
mod common;
use common::*;
use ledger::admission::{
    admit_claim_type, admit_refute_type, encode_claim_payload, AdmissionAct, AdmissionPolicy, AdmitRefutePayload, CheckerClaim,
};
use ledger::cbor::Canonical;
use ledger::ids::{admit_commit, admitted_id};

/// Minimal WASM binary encoder helpers so tests construct exact Rattle `answers`-ABI modules without external tools.
fn leb_u32(mut n: u32) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut b = (n & 0x7f) as u8;
        n >>= 7;
        if n != 0 {
            b |= 0x80;
        }
        out.push(b);
        if n == 0 {
            break;
        }
    }
    out
}
fn leb_i64(mut n: i64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        let done = (n == 0 && (b & 0x40) == 0) || (n == -1 && (b & 0x40) != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
    out
}
fn section(id: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![id];
    out.extend(leb_u32(body.len() as u32));
    out.extend(body);
    out
}
fn str_enc(s: &str) -> Vec<u8> {
    let mut out = leb_u32(s.len() as u32);
    out.extend_from_slice(s.as_bytes());
    out
}
fn vec_enc(items: &[Vec<u8>]) -> Vec<u8> {
    let mut out = leb_u32(items.len() as u32);
    for item in items {
        out.extend(item);
    }
    out
}

/// Builds a Rattle `answers`-ABI WASM module with imports:
///   func 0: host."0" () -> ()           (overflow)
///   func 1: host."1" () -> ()           (panic)
///   func 2: host."2" (i64 x 7) -> i64   (system)
///   func 3: host."3" (i64) -> i64       (maps)
///   func 4: host."4" (i64, i64) -> i64  (unmaps)
///   func 5: host."5" (i64, i64, i64) -> i64 (moves)
///   mem  0: host."m" (min `initial_pages`)
/// and exports `f0` (empty) and `f1` (entry, with `entry_body` and `locals` of i64, plus optional static `data` at offset 64).
fn build_rattle_module(initial_pages: u32, i64_locals: u32, entry_body: &[u8], data_at_64: &[u8]) -> Bytes {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    // Type section:
    // 0: () -> ()
    // 1: (i64 x 7) -> i64
    // 2: (i64) -> i64
    // 3: (i64, i64) -> i64
    // 4: (i64, i64, i64) -> i64
    let types = vec![
        vec![0x60, 0x00, 0x00],
        vec![0x60, 0x07, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
        vec![0x60, 0x01, 0x7e, 0x01, 0x7e],
        vec![0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e],
        vec![0x60, 0x03, 0x7e, 0x7e, 0x7e, 0x01, 0x7e],
    ];
    out.extend(section(1, &vec_enc(&types)));

    // Import section: host.0..host.5 + host.m
    let imp_fn = |name: &str, ty: u32| -> Vec<u8> {
        let mut v = str_enc("host");
        v.extend(str_enc(name));
        v.push(0x00);
        v.extend(leb_u32(ty));
        v
    };
    let mut imp_mem = str_enc("host");
    imp_mem.extend(str_enc("m"));
    imp_mem.push(0x02); // memory
    imp_mem.push(0x00); // min only
    imp_mem.extend(leb_u32(initial_pages));
    let imports = vec![
        imp_fn("0", 0),
        imp_fn("1", 0),
        imp_fn("2", 1),
        imp_fn("3", 2),
        imp_fn("4", 3),
        imp_fn("5", 4),
        imp_mem,
    ];
    out.extend(section(2, &vec_enc(&imports)));

    // Function section: f0 (idx 6) and f1 (idx 7), both type 0
    out.extend(section(3, &vec_enc(&[vec![0], vec![0]])));

    // Export section: f0 -> 6, f1 -> 7
    let exp = |name: &str, idx: u32| -> Vec<u8> {
        let mut v = str_enc(name);
        v.push(0x00);
        v.extend(leb_u32(idx));
        v
    };
    out.extend(section(7, &vec_enc(&[exp("f0", 6), exp("f1", 7)])));

    // Code section
    let f0_code = vec![0x02, 0x00, 0x0b]; // 0 locals, end
    let mut f1_body = Vec::new();
    if i64_locals > 0 {
        f1_body.push(0x01); // 1 local decl
        f1_body.extend(leb_u32(i64_locals));
        f1_body.push(0x7e); // i64
    } else {
        f1_body.push(0x00);
    }
    f1_body.extend_from_slice(entry_body);
    f1_body.push(0x0b); // end
    let mut f1_code = leb_u32(f1_body.len() as u32);
    f1_code.extend(f1_body);
    out.extend(section(10, &vec_enc(&[f0_code, f1_code])));

    if !data_at_64.is_empty() {
        let mut seg = vec![0x00, 0x41]; // mem 0, i32.const 64, end
        seg.extend(leb_i64(64));
        seg.push(0x0b);
        seg.extend(leb_u32(data_at_64.len() as u32));
        seg.extend_from_slice(data_at_64);
        out.extend(section(11, &vec_enc(&[seg])));
    }
    bytes(&out)
}

fn i64_const(v: i64) -> Vec<u8> {
    let mut out = vec![0x42];
    out.extend(leb_i64(v));
    out
}

fn call_sys(num: i64, a0: i64, a1: i64, a2: i64) -> Vec<u8> {
    let mut b = Vec::new();
    for x in [num, a0, a1, a2, 0, 0, 0] {
        b.extend(i64_const(x));
    }
    b.extend([0x10, 0x02]); // call 2 (system)
    b
}

/// Rattle `answers`-ABI contract that writes `answer_bytes` to stdout and exits 0.
fn rattle_static_answer(answer_bytes: &[u8]) -> Bytes {
    let mut body = Vec::new();
    body.extend(call_sys(1, 1, 64, answer_bytes.len() as i64)); // write(1, 64, len)
    body.push(0x1a); // drop
    body.extend(call_sys(231, 0, 0, 0)); // exit_group(0)
    body.push(0x1a);
    build_rattle_module(1, 0, &body, answer_bytes)
}

#[test]
fn rattle_answers_abi_host_semantics() {
    // 1. Echo module: reads input into heap allocated via `maps(65536)` -> `moves` to new page -> writes to stdout -> exit(0).
    let mut echo = Vec::new();
    // local 0 = maps(100) -> 65536
    echo.extend(i64_const(100));
    echo.extend([0x10, 0x03, 0x21, 0x00]); // call maps, local.set 0
    // local 1 = read(0, local 0, 100)
    echo.extend(i64_const(0));
    echo.extend(i64_const(0));
    echo.extend([0x20, 0x00]); // local.get 0
    echo.extend(i64_const(100));
    echo.extend(i64_const(0));
    echo.extend(i64_const(0));
    echo.extend(i64_const(0));
    echo.extend([0x10, 0x02, 0x21, 0x01]); // call system, local.set 1
    // local 2 = moves(local 0, local 1, 200) -> 131072 with copied bytes
    echo.extend([0x20, 0x00, 0x20, 0x01]);
    echo.extend(i64_const(200));
    echo.extend([0x10, 0x05, 0x21, 0x02]); // call moves, local.set 2
    // write(1, local 2, local 1)
    echo.extend(i64_const(1));
    echo.extend(i64_const(1));
    echo.extend([0x20, 0x02, 0x20, 0x01]);
    echo.extend(i64_const(0));
    echo.extend(i64_const(0));
    echo.extend(i64_const(0));
    echo.extend([0x10, 0x02, 0x1a]); // call system, drop
    // unmaps(local 0, 100) -> drop
    echo.extend([0x20, 0x00]);
    echo.extend(i64_const(100));
    echo.extend([0x10, 0x04, 0x1a]);
    // exit_group(0)
    echo.extend(call_sys(231, 0, 0, 0));
    echo.push(0x1a);
    let echo_mod = build_rattle_module(1, 3, &echo, &[]);
    assert_eq!(things::run(&echo_mod, 1_000, b"hello rattle").as_deref(), Some(b"hello rattle".as_slice()));

    // 2. Unsigned i64 edge cases: maps(-1) returns 0, read(-1 size) returns -38 (ENOSYS), then writes [42] and exits 0.
    let mut unsigned = Vec::new();
    unsigned.extend(i64_const(-1));
    unsigned.extend([0x10, 0x03]); // maps(-1) -> 0
    unsigned.extend(i64_const(0));
    unsigned.extend([0x52, 0x04, 0x40, 0x10, 0x01, 0x0b]); // if != 0 then panic()
    unsigned.extend(call_sys(0, 0, 64, -1)); // read with size = u64::MAX -> -38
    unsigned.extend(i64_const(-38));
    unsigned.extend([0x52, 0x04, 0x40, 0x10, 0x01, 0x0b]); // if != -38 then panic()
    unsigned.extend(call_sys(1, 1, 64, 1));
    unsigned.push(0x1a);
    unsigned.extend(call_sys(231, 0, 0, 0));
    unsigned.push(0x1a);
    let unsigned_mod = build_rattle_module(1, 0, &unsigned, &[42]);
    assert_eq!(things::run(&unsigned_mod, 1_000, b"").as_deref(), Some([42u8].as_slice()));

    // 3. Non-zero exit, panic, overflow, zero writes, two writes all return None.
    let mut exit1 = Vec::new();
    exit1.extend(call_sys(1, 1, 64, 1));
    exit1.push(0x1a);
    exit1.extend(call_sys(231, 1, 0, 0));
    exit1.push(0x1a);
    assert_eq!(things::run(&build_rattle_module(1, 0, &exit1, &[1]), 1_000, b""), None);

    let panic_mod = build_rattle_module(1, 0, &[0x10, 0x01], &[]);
    assert_eq!(things::run(&panic_mod, 1_000, b""), None);

    let overflow_mod = build_rattle_module(1, 0, &[0x10, 0x00], &[]);
    assert_eq!(things::run(&overflow_mod, 1_000, b""), None);

    let mut two_writes = Vec::new();
    two_writes.extend(call_sys(1, 1, 64, 1));
    two_writes.push(0x1a);
    two_writes.extend(call_sys(1, 1, 64, 1));
    two_writes.push(0x1a);
    two_writes.extend(call_sys(231, 0, 0, 0));
    two_writes.push(0x1a);
    assert_eq!(things::run(&build_rattle_module(1, 0, &two_writes, &[7]), 1_000, b""), None);

    // 4. Infinite loop runs out of fuel and returns None deterministically.
    let inf_loop = build_rattle_module(1, 0, &[0x03, 0x40, 0x0c, 0x00, 0x0b], &[]);
    assert_eq!(things::run(&inf_loop, 10, b""), None);
}

#[test]
fn law_governed_rattle_contract_admission_and_conviction() {
    // Enrolled checkers: 10, 11, 12 with L = 1 -> needs L + 1 = 2 claims to admit or convict.
    let mut checkers = vec![who(10), who(11), who(12)];
    checkers.sort();
    let policy = AdmissionPolicy { liars: 1, checkers: checkers.clone() };
    let laws = sha256(b"pool-laws-v1");
    let proof = sha256(b"antt-image-proof-archive-v1");

    // A Rattle answers-ABI contract that returns Answer::Yes writing state slot 0 = b"ok".
    let yes = Answer::Yes {
        once: false,
        over: false,
        state: vec![Puts { at: 0, value: Some(bytes(b"ok")) }],
        takes: vec![],
        wants: vec![],
        becomes: None,
    };
    let rattle_prog = rattle_static_answer(&encode(&yes));
    let module_id = content_ref(&rattle_prog);

    // Build ledger with admission policy configured.
    let mut ledger = Ledger::new(std::slice::from_ref(&rattle_prog));
    let place_with_policy = {
        let mut p = place();
        let home = Map::new().bytes("logId", &[1; 32]).put("source", |out| out.push(0xf6)).text("domainId", "home");
        let checkable = Map::new().put("home", |out| home.write(out));
        let config = Map::new()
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
        let raw = encode(&Payload { evidence: vec![], transaction: encode(&t).into() });
        let fact = Fact { id: sha256(&raw), at_ms: l.now, author: Some(author.to_vec()), payload: raw, shown: vec![] };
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
            admissions: vec![],
            definitions: vec![],
            rows: vec![],
            takes: vec![],
            wants: vec![],
            statements: vec![],
            valid_from_ms: None,
            valid_until_ms: None,
            signers: vec![signer],
        }
    };

    // 1. Invoking the Rattle contract with `laws` before admission MUST fail with `program:not_admitted`.
    let mut law_ask = ask(None, &rattle_prog, &0u64, &[]);
    law_ask.laws = Some(laws);
    let mut create = base(who(ALICE));
    create.asks = vec![law_ask.clone()];
    assert_eq!(run_body(&mut ledger, &[ALICE], create, vec![]), "program:not_admitted");

    // 2. Non-checker cannot commit -> `admit:not_checker`.
    let marks0 = sha256(b"run-marks-c0");
    let marks1 = sha256(b"run-marks-c1");
    let mut bad_commit = base(who(ALICE));
    bad_commit.admissions = vec![AdmissionAct::Commit {
        laws,
        module: module_id,
        checker: who(ALICE),
        commitment: admit_commit(&laws, &module_id, &proof, &who(ALICE), &marks0),
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], bad_commit, vec![]), "admit:not_checker");

    // 3. Reveal before commit -> `admit:uncommitted`; with only 1 claim (< L+1=2) -> `admit:too_few_claims`.
    let make_claim_stmt = |checker: Id, marks: Id| -> SignedStatement {
        let core = StatementCore {
            log_id: place_with_policy.log,
            type_id: admit_claim_type(),
            payload: encode_claim_payload(laws, module_id, proof, marks, true),
            signers: vec![checker],
            domain_id: DomainId::new(&place_with_policy.domain).unwrap(),
        };
        let sig = decode(&encode(&bytes(&sign(&checker, &core.digest())))).unwrap();
        SignedStatement { core, signatures: vec![sig] }
    };
    let s0 = make_claim_stmt(checkers[0], marks0);
    let s1 = make_claim_stmt(checkers[1], marks1);

    let mut too_few = base(who(ALICE));
    too_few.statements = vec![s0.core.digest()];
    too_few.admissions = vec![AdmissionAct::Admit {
        laws,
        proof,
        module: module_id,
        claims: vec![CheckerClaim { marks: marks0, checker: checkers[0], statement: s0.core.digest() }],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], too_few, vec![s0.clone()]), "admit:too_few_claims");

    let mut uncommitted = base(who(ALICE));
    uncommitted.statements = vec![s0.core.digest(), s1.core.digest()];
    uncommitted.admissions = vec![AdmissionAct::Admit {
        laws,
        proof,
        module: module_id,
        claims: vec![
            CheckerClaim { marks: marks0, checker: checkers[0], statement: s0.core.digest() },
            CheckerClaim { marks: marks1, checker: checkers[1], statement: s1.core.digest() },
        ],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], uncommitted.clone(), vec![s0.clone(), s1.clone()]), "admit:uncommitted");

    // 4. Phase 1: two enrolled checkers (L + 1 = 2) commit their per-checker run marks.
    let who_idx = |id: Id| -> u8 { [10u8, 11, 12].into_iter().find(|n| who(*n) == id).unwrap() };
    for (checker, marks) in [(checkers[0], marks0), (checkers[1], marks1)] {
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
        commitment: admit_commit(&laws, &module_id, &proof, &checkers[0], &marks0),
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
            CheckerClaim { marks: marks0, checker: checkers[0], statement: s0.core.digest() },
            CheckerClaim { marks: marks1, checker: checkers[1], statement: s1.core.digest() },
        ],
    }];
    assert_eq!(run_body(&mut ledger, &[ALICE], admit_tx, vec![s0.clone(), s1.clone()]), "accepted");
    assert!(ledger.world.row(ledger.at, &(Topic::Admitted(admitted_id(&laws, &module_id)), Table::Admitted, vec![])).is_some());

    // 6. Now creating & invoking the law-governed Rattle `answers`-ABI contract succeeds and writes state!
    let mut create_ok = base(who(ALICE));
    create_ok.asks = vec![law_ask.clone()];
    let thing = thing_id(&create_ok.tx_id(), 0);
    assert_eq!(run_body(&mut ledger, &[ALICE], create_ok, vec![]), "accepted");
    assert_eq!(ledger.world.row(ledger.at, &(Topic::Account(thing), Table::State, b"book".to_vec())).as_deref(), Some(b"ok".as_slice()));

    // Calling the existing thing with wrong laws fails with `ask:other_laws`.
    let mut wrong_laws = ask(Some(thing), &rattle_prog, &0u64, &[]);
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
    let mut call_convicted = ask(Some(thing), &rattle_prog, &0u64, &[]);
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
