//! Runs contract WASM modules in `wasmi` with Chronolog's `state` host imports,
//! for the native Rust oracle and test suites.
use book::cbor::{decode, whole, write_bytes};
use book::ids::Id;
use book::imports::{write_shown_parts, ShownPart};
use book::maps::{Fields, Map};
use book::work::UNIT;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use wasmi::{Caller, Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder};

const MEMORY: usize = 16 << 20;
const MAX_ANSWER_BYTES: usize = 64 * 1024;

thread_local! {
    static MODULES: RefCell<(Engine, HashMap<Vec<u8>, Option<Module>>)> =
        RefCell::new((Engine::new(Config::default().consume_fuel(true)), HashMap::new()));
}

struct ContractHost {
    limits: StoreLimits,
    rows: BTreeMap<Vec<u8>, Vec<u8>>,
    last_answer: Vec<u8>,
    /// The programs that the entry declares. Of any other there is no verdict, as in Chronolog's runner.
    declared: Vec<Id>,
    verdict: fn(&Id, &[u8]) -> Option<Vec<u8>>,
}

fn decode_key_path(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.len() < 4 { return None; }
    let steps = u32::from_le_bytes(bytes[0..4].try_into().ok()?) as usize;
    if steps != 1 { return None; }
    let len = u32::from_le_bytes(bytes.get(4..8)?.try_into().ok()?) as usize;
    let step = bytes.get(8..8 + len)?;
    step.strip_prefix(&[2u8]).map(|k| k.to_vec())
}

fn pack_steps(steps: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for s in steps {
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
        out.extend_from_slice(s);
    }
    out
}

fn read_mem(caller: &Caller<'_, ContractHost>, ptr: u32, len: u32) -> Option<Vec<u8>> {
    let mem = caller.get_export("memory")?.into_memory()?;
    let mut buf = vec![0u8; len as usize];
    mem.read(caller, ptr as usize, &mut buf).ok()?;
    Some(buf)
}

fn link_state(linker: &mut Linker<ContractHost>) {
    let _ = linker.func_wrap("state", "topic", |_: Caller<'_, ContractHost>, _ptr: u32, _len: u32| -> u32 { 0 });
    let _ = linker.func_wrap("state", "get", |mut caller: Caller<'_, ContractHost>, _topic: u32, ptr: u32, len: u32| -> i32 {
        let Some(p) = read_mem(&caller, ptr, len) else { return -1 };
        let Some(key) = decode_key_path(&p) else { return -1 };
        let Some(val) = caller.data().rows.get(&key).cloned() else { return -1 };
        let mut cbor = Vec::with_capacity(val.len() + 5);
        write_bytes(&mut cbor, &val);
        let n = cbor.len() as i32;
        caller.data_mut().last_answer = cbor;
        n
    });
    let _ = linker.func_wrap("state", "answer", |mut caller: Caller<'_, ContractHost>, ptr: u32| {
        let data = std::mem::take(&mut caller.data_mut().last_answer);
        if let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) {
            let _ = mem.write(&mut caller, ptr as usize, &data);
        }
    });
    let _ = linker.func_wrap("state", "has", |caller: Caller<'_, ContractHost>, _topic: u32, ptr: u32, len: u32| -> u32 {
        let Some(p) = read_mem(&caller, ptr, len) else { return 0 };
        let Some(key) = decode_key_path(&p) else { return 0 };
        u32::from(caller.data().rows.contains_key(&key))
    });
    let _ = linker.func_wrap("state", "set", |mut caller: Caller<'_, ContractHost>, _topic: u32, pptr: u32, plen: u32, vptr: u32, vlen: u32| {
        let (Some(p), Some(v)) = (read_mem(&caller, pptr, plen), read_mem(&caller, vptr, vlen)) else { return };
        let Some(key) = decode_key_path(&p) else { return };
        if let Ok(raw) = whole(&v, |r| r.bytes()) {
            caller.data_mut().rows.insert(key, raw.to_vec());
        }
    });
    let _ = linker.func_wrap("state", "offer", |mut caller: Caller<'_, ContractHost>, _topic: u32, pptr: u32, plen: u32, vptr: u32, vlen: u32| {
        let (Some(p), Some(v)) = (read_mem(&caller, pptr, plen), read_mem(&caller, vptr, vlen)) else { return };
        let Some(key) = decode_key_path(&p) else { return };
        if let Ok(raw) = whole(&v, |r| r.bytes()) {
            caller.data_mut().rows.insert(key, raw.to_vec());
        }
    });
    let _ = linker.func_wrap("state", "drop", |mut caller: Caller<'_, ContractHost>, _topic: u32, pptr: u32, plen: u32| {
        let Some(p) = read_mem(&caller, pptr, plen) else { return };
        let Some(key) = decode_key_path(&p) else { return };
        caller.data_mut().rows.remove(&key);
    });
    let _ = linker.func_wrap(
        "state",
        "list",
        |mut caller: Caller<'_, ContractHost>, _topic: u32, _pptr: u32, _plen: u32, most: u32, aptr: u32, alen: u32| -> i32 {
            let after = if alen == 0 { Vec::new() } else { read_mem(&caller, aptr, alen).unwrap_or_default() };
            let steps: Vec<Vec<u8>> = caller
                .data()
                .rows
                .keys()
                .map(|k| [&[2u8][..], k].concat())
                .filter(|s| after.is_empty() || s.as_slice() > after.as_slice())
                .take(most as usize)
                .collect();
            let packed = pack_steps(&steps);
            let n = packed.len() as i32;
            caller.data_mut().last_answer = packed;
            n
        },
    );
    let _ = linker.func_wrap(
        "state",
        "differ",
        |mut caller: Caller<'_, ContractHost>, _pptr: u32, _plen: u32, _most: u32, _aptr: u32, _alen: u32| -> i32 {
            caller.data_mut().last_answer.clear();
            0
        },
    );
    let _ = linker.func_wrap(
        "state",
        "verdict",
        |mut caller: Caller<'_, ContractHost>, mptr: u32, ptr: u32, len: u32| -> i32 {
            let (Some(mb), Some(msg)) = (read_mem(&caller, mptr, 32), read_mem(&caller, ptr, len)) else { return -1 };
            let Ok(module): Result<Id, _> = mb.try_into() else { return -1 };
            if !caller.data().declared.contains(&module) { return -1 }
            let Some(ans) = (caller.data().verdict)(&module, &msg) else { return -1 };
            let n = ans.len() as i32;
            caller.data_mut().last_answer = ans;
            n
        },
    );
    let _ = linker.func_wrap("state", "declared", |caller: Caller<'_, ContractHost>, hptr: u32| -> u32 {
        read_mem(&caller, hptr, 32).is_some_and(|h| caller.data().declared.iter().any(|d| d[..] == h[..])) as u32
    });
    let _ = linker.func_wrap("state", "law_shown", |_: Caller<'_, ContractHost>, _p: u32, _l: u32| -> u32 { 0 });
    let _ = linker.func_wrap("state", "zk_verify", |_: Caller<'_, ContractHost>, _c: u32, _pl: u32, _pr: u32, _f: u32| -> i32 { -1 });
}

/// Output of running a contract module on one `run` call.
pub enum ContractOutcome {
    Accepted { up: Vec<u8>, rows: BTreeMap<Vec<u8>, Vec<u8>>, over: bool },
    Refused { code: String },
    Failed,
}

/// Run a contract WASM module with its own topic rows and Chronolog's `run` message.
pub fn run_contract(
    bytes: &[u8],
    module_hash: &Id,
    log_id: &Id,
    domain_id: &str,
    at_ms: u64,
    fact_id: &Id,
    input: &[u8],
    shown: &[ShownPart],
    all: &[u8],
    each: &[u8],
    units: u64,
    initial_rows: BTreeMap<Vec<u8>, Vec<u8>>,
    declared: &[Id],
    verdict: fn(&Id, &[u8]) -> Option<Vec<u8>>,
) -> ContractOutcome {
    let (engine, module) = MODULES.with_borrow_mut(|(engine, known)| {
        let module = known.entry(bytes.to_vec()).or_insert_with(|| Module::new(engine, bytes).ok());
        (engine.clone(), module.clone())
    });
    let Some(module) = module else { return ContractOutcome::Failed };
    let host = ContractHost {
        limits: StoreLimitsBuilder::new().memory_size(MEMORY).build(),
        rows: initial_rows,
        last_answer: Vec::new(),
        declared: declared.to_vec(),
        verdict,
    };
    let mut store = Store::new(&engine, host);
    store.limiter(|h| &mut h.limits);
    let Some(fuel) = units.checked_mul(UNIT) else { return ContractOutcome::Failed };
    if store.set_fuel(fuel).is_err() { return ContractOutcome::Failed; }
    let mut linker = Linker::new(&engine);
    link_state(&mut linker);
    let Ok(instance) = linker.instantiate_and_start(&mut store, &module) else { return ContractOutcome::Failed };
    let Some(memory) = instance.get_memory(&store, "memory") else { return ContractOutcome::Failed };
    let Ok(alloc_fn) = instance.get_typed_func::<u32, u32>(&store, "alloc") else { return ContractOutcome::Failed };
    let Ok(call_fn) = instance.get_typed_func::<(u32, u32), u64>(&store, "call") else { return ContractOutcome::Failed };

    let message = Map::of("run")
        .bytes("config", &[])
        .put("place", |out| {
            Map::new().bytes("log", log_id).text("domain", domain_id).bytes("creator", &[0; 32]).bytes("module", module_hash).write(out);
        })
        .put("fact", |out| {
            let fact = Map::new().bytes("id", fact_id).number("atMs", at_ms).bytes("payload", input).bytes("seal", &[]);
            if shown.is_empty() { fact } else { fact.put("shown", |out| write_shown_parts(shown, out)) }.write(out);
        })
        .put("given", |out| {
            Map::new().bytes("all", all).bytes("each", each).write(out);
        })
        .encode();

    let Ok(len) = u32::try_from(message.len()) else { return ContractOutcome::Failed };
    let Ok(at) = alloc_fn.call(&mut store, len) else { return ContractOutcome::Failed };
    if memory.write(&mut store, at as usize, &message).is_err() { return ContractOutcome::Failed; }
    let Ok(packed) = call_fn.call(&mut store, (at, len)) else { return ContractOutcome::Failed };
    let (ptr, out_len) = ((packed >> 32) as usize, (packed & 0xffff_ffff) as usize);
    if out_len > MAX_ANSWER_BYTES { return ContractOutcome::Failed; }
    let Some(raw) = memory.data(&store).get(ptr..ptr.saturating_add(out_len)) else { return ContractOutcome::Failed };
    let Ok(mut f) = Fields::open(raw) else { return ContractOutcome::Failed };
    let Ok(kind) = f.text("kind") else { return ContractOutcome::Failed };
    if kind != "judged" { return ContractOutcome::Failed; }
    let Ok(code) = f.text("code") else { return ContractOutcome::Failed };
    if code != "accepted" {
        return ContractOutcome::Refused { code: code.to_string() };
    }
    let up = f.maybe_bytes("up").ok().flatten().unwrap_or(&[]).to_vec();
    let over = f.some::<bool>("over").ok().flatten().unwrap_or(false);
    let _ = decode::<book::ask::Word>(&up);
    ContractOutcome::Accepted { up, rows: store.into_data().rows, over }
}

/// Load a built contract WASM module from `target/wasm32-unknown-unknown/contract`.
#[cfg(not(target_arch = "wasm32"))]
pub fn module(name: &str) -> std::rc::Rc<[u8]> {
    let from = std::env::var("CONTRACTS")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../target/wasm32-unknown-unknown/contract").into());
    std::fs::read(format!("{from}/{name}.wasm")).expect("the contracts have to be built first").into()
}
