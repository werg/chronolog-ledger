//! The programs of things for the suites, in an engine that is Rust too. A replica runs them in its own, after Chronolog has put a meter into them. The
//! two agree on every answer, but not on the last instruction before the work is used up.
//!
//! Two deterministic contract ABIs are supported:
//! 1. Standard Chronolog import-free contracts: exports `memory`, `alloc(len) -> ptr`, `call(ptr, len) -> (ptr << 32) | len`.
//! 2. Verified Rattle `answers`-ABI contracts (`Wasm.Promise.asked` / `chronolog-rattle/wasm/answers/host.mjs`):
//!    imports `"host"."m"` (linear memory up to 64 MiB) and `"host"."0".."5"` (overflow, panic, system, maps, unmaps, moves),
//!    exports entry `f<N>` (highest `N`). Succeeds iff `exit_group(0)` was called and stdout received exactly one answer.
use ledger::ask::MAX_ANSWER_BYTES;
use ledger::work::UNIT;
use std::cell::RefCell;
use std::collections::HashMap;
use wasmi::{Caller, Config, Engine, Error, ExternType, Linker, Memory, MemoryType, Module, Store, StoreLimits, StoreLimitsBuilder, ValType};

const MEMORY: usize = 16 << 20;
const RATTLE_PAGE_BYTES: u64 = 65_536;
const RATTLE_MAX_PAGES: u32 = 1024;
const RATTLE_MOST_IO_BYTES: u64 = 1 << 30;
const ENOSYS: i64 = -38;
const EXIT_ABORT: i32 = -1;

thread_local! {
    static MODULES: RefCell<(Engine, HashMap<Vec<u8>, Option<Module>>)> = RefCell::new((Engine::new(Config::default().consume_fuel(true)), HashMap::new()));
}

/// What a module says to one question, in an instance of its own. None for whatever is no answer: it imports something unsupported, traps, or runs out of anything.
pub fn run(bytes: &[u8], units: u32, message: &[u8]) -> Option<Vec<u8>> {
    let (engine, module) = MODULES.with_borrow_mut(|(engine, known)| {
        let module = known.entry(bytes.to_vec()).or_insert_with(|| Module::new(engine, bytes).ok());
        (engine.clone(), module.clone())
    });
    let module = module?;
    if module.imports().len() == 0 {
        return run_alloc_call(&engine, &module, units, message);
    }
    if let Some((initial_pages, max_pages, entry)) = detect_rattle_answers(&module) {
        return run_rattle_answers(&engine, &module, initial_pages, max_pages, &entry, units, message);
    }
    None
}

fn run_alloc_call(engine: &Engine, module: &Module, units: u32, message: &[u8]) -> Option<Vec<u8>> {
    let mut store = Store::<StoreLimits>::new(engine, StoreLimitsBuilder::new().memory_size(MEMORY).build());
    store.limiter(|limits| limits);
    store.set_fuel(u64::from(units).checked_mul(UNIT)?).ok()?;
    let instance = Linker::new(engine).instantiate_and_start(&mut store, module).ok()?;
    let memory = instance.get_memory(&store, "memory")?;
    let length = u32::try_from(message.len()).ok()?;
    let at = instance.get_typed_func::<u32, u32>(&store, "alloc").ok()?.call(&mut store, length).ok()?;
    memory.write(&mut store, at as usize, message).ok()?;
    let answer = instance.get_typed_func::<(u32, u32), u64>(&store, "call").ok()?.call(&mut store, (at, length)).ok()?;
    let (at, length) = ((answer >> 32) as usize, (answer & 0xffff_ffff) as usize);
    let answer = memory.data(&store).get(at..at.checked_add(length)?)?;
    Some(answer.to_vec()).filter(|a| a.len() <= MAX_ANSWER_BYTES)
}

/// Checks whether `module` conforms to the Rattle `answers`-ABI (`Wasm.Promise.asked`) and returns `(initial_pages, max_pages, entry_export_name)`.
pub fn detect_rattle_answers(module: &Module) -> Option<(u32, u32, String)> {
    let mut mem_bounds: Option<(u32, u32)> = None;
    for import in module.imports() {
        if import.module() != "host" {
            return None;
        }
        match (import.name(), import.ty()) {
            ("m", ExternType::Memory(mem)) => {
                if mem_bounds.is_some() || mem.is_64() {
                    return None;
                }
                let min = mem.minimum();
                if min < 1 || min > u64::from(RATTLE_MAX_PAGES) {
                    return None;
                }
                let max = match mem.maximum() {
                    Some(m) if m < min => return None,
                    Some(m) => m.min(u64::from(RATTLE_MAX_PAGES)) as u32,
                    None => RATTLE_MAX_PAGES,
                };
                mem_bounds = Some((min as u32, max));
            }
            ("0" | "1", ExternType::Func(f)) if f.params().is_empty() && f.results().is_empty() => {}
            ("2", ExternType::Func(f)) if f.params() == [ValType::I64; 7] && f.results() == [ValType::I64] => {}
            ("3", ExternType::Func(f)) if f.params() == [ValType::I64] && f.results() == [ValType::I64] => {}
            ("4", ExternType::Func(f)) if f.params() == [ValType::I64; 2] && f.results() == [ValType::I64] => {}
            ("5", ExternType::Func(f)) if f.params() == [ValType::I64; 3] && f.results() == [ValType::I64] => {}
            _ => return None,
        }
    }
    let (initial_pages, max_pages) = mem_bounds?;
    let mut best: Option<(u64, String)> = None;
    for export in module.exports() {
        let Some(rest) = export.name().strip_prefix('f') else { continue };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Ok(index) = rest.parse::<u64>() else { continue };
        if let ExternType::Func(f) = export.ty() {
            if f.params().is_empty() && f.results().is_empty() && best.as_ref().is_none_or(|(n, _)| index > *n) {
                best = Some((index, export.name().to_owned()));
            }
        }
    }
    Some((initial_pages, max_pages, best?.1))
}

struct RattleState {
    limits: StoreLimits,
    memory: Option<Memory>,
    max_pages: u32,
    input: Vec<u8>,
    taken: usize,
    answers: Vec<Vec<u8>>,
    oversized: bool,
    status: Option<u8>,
}

fn map_rattle_pages(caller: &mut Caller<'_, RattleState>, raw_size: i64) -> u64 {
    let size = raw_size as u64;
    let max_pages = caller.data().max_pages;
    if size > u64::from(max_pages) * RATTLE_PAGE_BYTES {
        return 0;
    }
    let Some(mem) = caller.data().memory else { return 0 };
    let old = mem.size(&*caller);
    let more = size.div_ceil(RATTLE_PAGE_BYTES);
    if old == 0 || old.saturating_add(more) > u64::from(max_pages) {
        return 0;
    }
    if more > 0 && mem.grow(&mut *caller, more).is_err() {
        return 0;
    }
    old * RATTLE_PAGE_BYTES
}

fn run_rattle_answers(engine: &Engine, module: &Module, initial_pages: u32, max_pages: u32, entry: &str, units: u32, message: &[u8]) -> Option<Vec<u8>> {
    let state = RattleState {
        limits: StoreLimitsBuilder::new().memory_size((u64::from(max_pages) * RATTLE_PAGE_BYTES) as usize).build(),
        memory: None,
        max_pages,
        input: message.to_vec(),
        taken: 0,
        answers: Vec::new(),
        oversized: false,
        status: None,
    };
    let mut store = Store::new(engine, state);
    store.limiter(|s| &mut s.limits);
    store.set_fuel(u64::from(units).checked_mul(UNIT)?).ok()?;
    let memory = Memory::new(&mut store, MemoryType::new(initial_pages, Some(max_pages))).ok()?;
    store.data_mut().memory = Some(memory);

    let mut linker = Linker::<RattleState>::new(engine);
    linker.define("host", "m", memory).ok()?;
    linker.func_wrap("host", "0", || -> Result<(), Error> { Err(Error::i32_exit(EXIT_ABORT)) }).ok()?;
    linker.func_wrap("host", "1", || -> Result<(), Error> { Err(Error::i32_exit(EXIT_ABORT)) }).ok()?;
    linker
        .func_wrap(
            "host",
            "2",
            |mut caller: Caller<'_, RattleState>, raw_num: i64, raw_file: i64, raw_addr: i64, raw_size: i64, _a4: i64, _a5: i64, _a6: i64| -> Result<i64, Error> {
                let number = raw_num as u64;
                let file = raw_file as u64;
                let address = raw_addr as u64;
                let size = raw_size as u64;
                if number == 231 {
                    let code = (file & 255) as u8;
                    caller.data_mut().status = Some(code);
                    return Err(Error::i32_exit(i32::from(code)));
                }
                if size > RATTLE_MOST_IO_BYTES {
                    return Ok(ENOSYS);
                }
                let Some(mem) = caller.data().memory else {
                    return Err(Error::i32_exit(EXIT_ABORT));
                };
                if number == 0 && file == 0 {
                    let addr = usize::try_from(address).map_err(|_| Error::i32_exit(EXIT_ABORT))?;
                    let want = usize::try_from(size).map_err(|_| Error::i32_exit(EXIT_ABORT))?;
                    let (data, st) = mem.data_and_store_mut(&mut caller);
                    let avail = st.input.len().saturating_sub(st.taken);
                    let n = avail.min(want);
                    let end = addr.checked_add(n).ok_or_else(|| Error::i32_exit(EXIT_ABORT))?;
                    let dst = data.get_mut(addr..end).ok_or_else(|| Error::i32_exit(EXIT_ABORT))?;
                    dst.copy_from_slice(&st.input[st.taken..st.taken + n]);
                    st.taken += n;
                    return Ok(n as i64);
                }
                if number == 1 && file == 1 {
                    let addr = usize::try_from(address).map_err(|_| Error::i32_exit(EXIT_ABORT))?;
                    let len = usize::try_from(size).map_err(|_| Error::i32_exit(EXIT_ABORT))?;
                    let end = addr.checked_add(len).ok_or_else(|| Error::i32_exit(EXIT_ABORT))?;
                    let (data, st) = mem.data_and_store_mut(&mut caller);
                    let slice = data.get(addr..end).ok_or_else(|| Error::i32_exit(EXIT_ABORT))?;
                    if len > MAX_ANSWER_BYTES || st.answers.len() >= 2 {
                        st.oversized = true;
                    } else {
                        st.answers.push(slice.to_vec());
                    }
                    return Ok(size as i64);
                }
                Ok(ENOSYS)
            },
        )
        .ok()?;
    linker
        .func_wrap("host", "3", |mut caller: Caller<'_, RattleState>, raw_size: i64| -> i64 { map_rattle_pages(&mut caller, raw_size) as i64 })
        .ok()?;
    linker.func_wrap("host", "4", |_addr: i64, _size: i64| -> i64 { 0 }).ok()?;
    linker
        .func_wrap("host", "5", |mut caller: Caller<'_, RattleState>, raw_addr: i64, raw_size: i64, raw_new_size: i64| -> i64 {
            let address = raw_addr as u64;
            let size = raw_size as u64;
            let new_size = raw_new_size as u64;
            let start = map_rattle_pages(&mut caller, raw_new_size);
            if start != 0 {
                let kept = size.min(new_size);
                let from = address.min(start);
                let end = from.saturating_add(kept).min(start);
                if end > from {
                    if let Some(mem) = caller.data().memory {
                        let data = mem.data_mut(&mut caller);
                        if let (Ok(f), Ok(e), Ok(s)) = (usize::try_from(from), usize::try_from(end), usize::try_from(start)) {
                            if e <= data.len() && s.saturating_add(e - f) <= data.len() {
                                data.copy_within(f..e, s);
                            }
                        }
                    }
                }
            }
            start as i64
        })
        .ok()?;

    let instance = linker.instantiate_and_start(&mut store, module).ok()?;
    let func = instance.get_typed_func::<(), ()>(&store, entry).ok()?;
    match func.call(&mut store, ()) {
        Ok(()) => {}
        Err(err) => {
            // Only an explicit `exit_group(0)` produces an answer; traps, fuel exhaustion, overflow, panic return None.
            if err.i32_exit_status() != Some(0) {
                return None;
            }
        }
    }
    let st = store.data();
    if st.oversized || st.status != Some(0) || st.answers.len() != 1 {
        return None;
    }
    let answer = st.answers[0].clone();
    Some(answer).filter(|a| a.len() <= MAX_ANSWER_BYTES)
}

/// A program of `crates/contracts`, which `scripts/contracts.sh` builds.
#[cfg(not(target_arch = "wasm32"))]
pub fn module(name: &str) -> std::rc::Rc<[u8]> {
    let from = std::env::var("CONTRACTS").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/wasm32-unknown-unknown/contract").into());
    std::fs::read(format!("{from}/{name}.wasm")).expect("the contracts have to be built first").into()
}
