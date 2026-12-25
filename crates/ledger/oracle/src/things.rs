//! The programs of things for the suites, in an engine that is Rust too. A replica runs them in its own, after Chronolog has put a meter into them. The
//! two agree on every answer, but not on the last instruction before the work is used up.
use ledger::ask::MAX_ANSWER_BYTES;
use ledger::work::UNIT;
use std::cell::RefCell;
use std::collections::HashMap;
use wasmi::{Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder};

const MEMORY: usize = 16 << 20;

thread_local! {
    static MODULES: RefCell<(Engine, HashMap<Vec<u8>, Option<Module>>)> = RefCell::new((Engine::new(Config::default().consume_fuel(true)), HashMap::new()));
}
/// What a module says to one question, in an instance of its own. None for whatever is no answer: it imports something, traps, or runs out of anything.
pub fn run(bytes: &[u8], units: u32, message: &[u8]) -> Option<Vec<u8>> {
    let (engine, module) = MODULES.with_borrow_mut(|(engine, known)| {
        let module = known.entry(bytes.to_vec()).or_insert_with(|| Module::new(engine, bytes).ok());
        (engine.clone(), module.clone())
    });
    let mut store = Store::<StoreLimits>::new(&engine, StoreLimitsBuilder::new().memory_size(MEMORY).build());
    store.limiter(|limits| limits);
    store.set_fuel(u64::from(units).checked_mul(UNIT)?).ok()?;
    let instance = Linker::new(&engine).instantiate_and_start(&mut store, &module?).ok()?;
    let memory = instance.get_memory(&store, "memory")?;
    let length = u32::try_from(message.len()).ok()?;
    let at = instance.get_typed_func::<u32, u32>(&store, "alloc").ok()?.call(&mut store, length).ok()?;
    memory.write(&mut store, at as usize, message).ok()?;
    let answer = instance.get_typed_func::<(u32, u32), u64>(&store, "call").ok()?.call(&mut store, (at, length)).ok()?;
    let (at, length) = ((answer >> 32) as usize, (answer & 0xffff_ffff) as usize);
    let answer = memory.data(&store).get(at..at.checked_add(length)?)?;
    Some(answer.to_vec()).filter(|a| a.len() <= MAX_ANSWER_BYTES)
}
/// A program of `crates/contracts`, which `scripts/contracts.sh` builds.
#[cfg(not(target_arch = "wasm32"))]
pub fn module(name: &str) -> std::rc::Rc<[u8]> {
    let from = std::env::var("CONTRACTS").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/wasm32-unknown-unknown/contract").into());
    std::fs::read(format!("{from}/{name}.wasm")).expect("the contracts have to be built first").into()
}
