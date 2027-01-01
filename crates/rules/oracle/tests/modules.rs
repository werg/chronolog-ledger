//! - `a_module_with_a_host_import_gets_no_answer`: a contract WASM module importing anything outside
//!   Chronolog's `state` interface fails instantiation and cannot answer.
//! - `undeclared_contract_module_is_refused`: a deal asking an undeclared contract module is refused (`program:none`).
mod common;
use common::*;

#[test]
fn a_module_with_a_host_import_gets_no_answer() {
    // `(import "host" "0" (func))`, and nothing else
    let module = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x02\x0a\x01\x04host\x010\0\0";
    assert!(wasmi::Module::new(&wasmi::Engine::default(), module).is_ok());
    let outcome = run_contract(
        module,
        &sha256(module),
        &LOG,
        &domain(),
        1_000,
        &[0; 32],
        b"",
        &[],
        b"",
        b"",
        10,
        BTreeMap::new(),
        &[],
        DOUBLE.verdict,
    );
    assert!(matches!(outcome, ContractOutcome::Failed));
}

#[test]
fn undeclared_contract_module_is_refused() {
    let mut l = Ledger::new(&[]);
    let fake_program = bytes(b"\0asm\x01\0\0\0");
    let d = Deal {
        asks: vec![begins(&fake_program, 1, encode(&0u64), &[])],
        ..deal(ALICE, 1)
    };
    assert_eq!(l.code(ALICE, d), "program:none");
}
