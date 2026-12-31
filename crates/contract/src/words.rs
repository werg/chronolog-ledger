//! Chronolog host words for contracts (Spec 04 §5).
use book::cbor::{whole, write_bytes};
use book::ids::Id;
use book::paths::contract_key_path;

mod raw {
    #[link(wasm_import_module = "state")]
    extern "C" {
        pub fn topic(name: *const u8, size: usize) -> u32;
        pub fn get(topic: u32, path: *const u8, size: usize) -> i32;
        pub fn answer(to: *mut u8);
        pub fn has(topic: u32, path: *const u8, size: usize) -> u32;
        pub fn list(topic: u32, path: *const u8, size: usize, most: u32, after: *const u8, after_size: usize) -> i32;
        pub fn differ(path: *const u8, size: usize, most: u32, after: *const u8, after_size: usize) -> i32;
        pub fn set(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn drop(topic: u32, path: *const u8, size: usize);
        pub fn offer(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn verdict(module: *const u8, message: *const u8, size: usize) -> i32;
        pub fn law_shown(program: *const u8, law: *const u8) -> u32;
        pub fn zk_verify(cert_hash: *const u8, place: *const u8, program: *const u8, flags: u32) -> i32;
    }
}

fn encode_path(steps: &[Vec<u8>]) -> Vec<u8> {
    let size = |n: usize| u32::try_from(n).expect("path short").to_le_bytes();
    let mut out = Vec::from(size(steps.len()));
    for step in steps {
        out.extend(size(step.len()));
        out.extend(step);
    }
    out
}

fn top_path() -> Vec<u8> {
    encode_path(&[])
}

fn key_path(key: &[u8]) -> Vec<u8> {
    encode_path(&contract_key_path(key))
}

fn read_answer(size: i32) -> Option<Vec<u8>> {
    let mut out = vec![0u8; usize::try_from(size).ok()?];
    unsafe { raw::answer(out.as_mut_ptr()) };
    Some(out)
}

fn unpack_steps(size: i32) -> Vec<Vec<u8>> {
    let all = read_answer(size).unwrap_or_default();
    let (mut rest, mut out) = (&all[..], Vec::new());
    while let Some((sz, tail)) = rest.split_first_chunk() {
        let len = u32::from_le_bytes(*sz) as usize;
        let (step, next) = tail.split_at(len);
        out.push(step.to_vec());
        rest = next;
    }
    out
}

pub fn own_topic() -> u32 {
    unsafe { raw::topic(b"".as_ptr(), 0) }
}

pub fn get_raw(topic: u32, key: &[u8]) -> Option<Vec<u8>> {
    let path = key_path(key);
    let bytes = read_answer(unsafe { raw::get(topic, path.as_ptr(), path.len()) })?;
    whole(&bytes, |r| r.bytes()).ok().map(|b| b.to_vec())
}

pub fn has_raw(topic: u32, key: &[u8]) -> bool {
    let path = key_path(key);
    unsafe { raw::has(topic, path.as_ptr(), path.len()) != 0 }
}

pub fn set_raw(topic: u32, key: &[u8], value: &[u8]) {
    let path = key_path(key);
    let mut cbor = Vec::with_capacity(value.len() + 5);
    write_bytes(&mut cbor, value);
    unsafe { raw::set(topic, path.as_ptr(), path.len(), cbor.as_ptr(), cbor.len()) };
}

pub fn offer_raw(topic: u32, key: &[u8], value: &[u8]) {
    let path = key_path(key);
    let mut cbor = Vec::with_capacity(value.len() + 5);
    write_bytes(&mut cbor, value);
    unsafe { raw::offer(topic, path.as_ptr(), path.len(), cbor.as_ptr(), cbor.len()) };
}

pub fn drop_raw(topic: u32, key: &[u8]) {
    let path = key_path(key);
    unsafe { raw::drop(topic, path.as_ptr(), path.len()) };
}

pub fn list_keys(topic: u32, prefix: &[u8]) -> Vec<Vec<u8>> {
    const PART: u32 = 256;
    let top = top_path();
    let mut keys = Vec::new();
    let mut after: Vec<u8> = Vec::new();
    loop {
        let batch = unpack_steps(unsafe { raw::list(topic, top.as_ptr(), top.len(), PART, after.as_ptr(), after.len()) });
        let more = batch.len() == PART as usize;
        if let Some(last) = batch.last() {
            after = last.clone();
        }
        for step in batch {
            if let Some(k) = step.strip_prefix(&[2u8]) {
                if k.starts_with(prefix) {
                    keys.push(k.to_vec());
                }
            }
        }
        if !more {
            return keys;
        }
    }
}

pub fn differ_keys(most: u32, after: &[u8]) -> Vec<Vec<u8>> {
    let top = top_path();
    unpack_steps(unsafe { raw::differ(top.as_ptr(), top.len(), most, after.as_ptr(), after.len()) })
}

pub fn ask_verdict(module: &Id, message: &[u8]) -> Option<Vec<u8>> {
    read_answer(unsafe { raw::verdict(module.as_ptr(), message.as_ptr(), message.len()) })
}

pub fn law_shown(program: &Id, law: &Id) -> bool {
    unsafe { raw::law_shown(program.as_ptr(), law.as_ptr()) != 0 }
}

pub fn zk_verify_raw(cert_hash: &Id, place: &Id, program: &Id, flags: u32) -> Option<Vec<u8>> {
    read_answer(unsafe { raw::zk_verify(cert_hash.as_ptr(), place.as_ptr(), program.as_ptr(), flags) })
}
