//! Ids and hash domains, over SHA-256, and amounts.
use crate::cbor::{encode, ensure, head, place, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use alloc::{rc::Rc, vec::Vec};
use crl_core::{sha256::hash, u256};

pub type Id = [u8; 32];
pub const KEY_BYTES: usize = 1952;
pub const SIGNATURE_BYTES: usize = 3309;

/// Something to be hashed under a name of its own.
struct Preimage(Vec<u8>);
impl Preimage {
    fn new(name: &str) -> Self {
        Self(name.as_bytes().to_vec())
    }
    fn raw(mut self, b: &[u8]) -> Self {
        self.0.extend_from_slice(b);
        self
    }
    fn index(self, n: u32) -> Self {
        self.raw(&n.to_be_bytes())
    }
    fn framed(self, s: &str) -> Self {
        self.index(place(s.len())).raw(s.as_bytes())
    }
    fn hash(self) -> Id {
        hash(&self.0)
    }
}
pub fn sha256(data: &[u8]) -> Id {
    hash(data)
}
pub fn prefixed(name: &str, payload: &[u8]) -> Id {
    Preimage::new(name).raw(payload).hash()
}
pub fn principal_id(key: &[u8]) -> Id {
    prefixed("chronolog/principal/v1", key)
}
pub fn resource_id(log: &Id, domain: &str, issuer: &Id, salt: &Id) -> Id {
    Preimage::new("chronolog-ledger/resource/v1").raw(log).framed(domain).raw(issuer).raw(salt).hash()
}
/// What a ledger's genesis is called, as if it were a transaction.
pub fn genesis_id(log: &Id, domain: &str) -> Id {
    Preimage::new("chronolog-ledger/genesis/v1").raw(log).framed(domain).hash()
}
pub fn fresh_object_id(tx: &Id, index: u32) -> Id {
    Preimage::new("chronolog-ledger/obj/v1").raw(tx).index(index).hash()
}
/// What a required signer signs.
pub fn signed_payload(log: &Id, domain: &str, tx: &Id) -> Id {
    Preimage::new("chronolog-ledger/tx-sig/v1").raw(log).framed(domain).raw(tx).hash()
}
pub fn request_key(log: &Id, domain: &str, signers: &Vec<Id>, command: &Id) -> Id {
    Preimage::new("chronolog-ledger/request/v1").raw(log).framed(domain).raw(&encode(signers)).raw(command).hash()
}
/// The hash of a map with one field, which a predicate can compute too.
pub fn field_hash(name: &str, write: impl FnOnce(&mut Vec<u8>)) -> Id {
    let mut out = Vec::new();
    head(&mut out, 5, 1);
    write_text(&mut out, name);
    write(&mut out);
    hash(&out)
}
/// The id under which a guarded object has accounts. It can never be the id of a key.
pub fn object_principal(object: &Id) -> Id {
    field_hash("chronolog-ledger/object-principal/v1", |out| object.write(out))
}
/// Chronolog's content address of bytes that link nothing: how a program is named.
pub fn content_ref(bytes: &[u8]) -> Id {
    let mut node = Vec::with_capacity(bytes.len() + 8);
    head(&mut node, 4, 2);
    write_bytes(&mut node, bytes);
    head(&mut node, 4, 0);
    Preimage::new("").framed("chronolog/cas/v1").raw(&[0]).raw(&node).hash()
}
/// Chronolog's id of the effect a request writes in a slot.
pub fn effect_id(log: &Id, partition: &str, author: &str, command: &str, slot: &str) -> Id {
    let commit = |kind: &str, value: &dyn Fn(&mut Vec<u8>)| {
        let mut out = Vec::new();
        head(&mut out, 5, 2);
        write_text(&mut out, "kind");
        write_text(&mut out, kind);
        write_text(&mut out, "value");
        value(&mut out);
        Preimage::new("").framed("chronolog/interpretation/v1").raw(&[0]).raw(&out).hash()
    };
    let fields = |out: &mut Vec<u8>, all: &[(&str, &str)]| {
        head(out, 5, all.len() as u64);
        for (k, v) in all {
            write_text(out, k);
            write_text(out, v);
        }
    };
    let request = commit("request", &|out| {
        fields(out, &[("logId", &hex(log)), ("topic", "application"), ("author", author), ("commandId", command), ("partition", partition)])
    });
    commit("effect", &|out| {
        head(out, 5, 3);
        write_text(out, "slot");
        write_text(out, slot);
        write_text(out, "request");
        write_text(out, &hex(&request));
        write_text(out, "generation");
        head(out, 0, 0);
    })
}
pub fn hex(b: &[u8]) -> alloc::string::String {
    b.iter().flat_map(|b| [b >> 4, b & 15]).map(|n| char::from_digit(n as u32, 16).unwrap_or('0')).collect()
}

/// The id of a domain, as Chronolog allows one: 1 to 128 characters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainId(Rc<str>);
impl DomainId {
    pub fn new(id: &str) -> Read<Self> {
        let inner = |b: &u8| b.is_ascii_alphanumeric() || b"._:-".contains(b);
        ensure(id.len() <= 128 && id.as_bytes().first().is_some_and(u8::is_ascii_alphanumeric) && id.bytes().all(|b| inner(&b)))?;
        Ok(Self(id.into()))
    }
}
impl core::ops::Deref for DomainId {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}
impl Cbor for DomainId {
    fn read(r: &mut Reader) -> Read<Self> {
        Self::new(r.text()?)
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_text(out, self);
    }
}

/// An amount, big-endian as on the wire, so that the order of the bytes is that of the numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Amount(pub u256::Word);
impl Amount {
    pub const ZERO: Self = Self([0; 32]);
    pub fn of(n: u64) -> Self {
        Self(u256::widen(n))
    }
    pub fn plus(self, other: Self) -> Option<Self> {
        u256::add(&self.0, &other.0).map(Self)
    }
    pub fn minus(self, other: Self) -> Option<Self> {
        u256::sub(&self.0, &other.0).map(Self)
    }
}
impl Cbor for Amount {
    fn read(r: &mut Reader) -> Read<Self> {
        Ok(Self(Cbor::read(r)?))
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}
/// The decimal form of an amount.
impl core::fmt::Display for Amount {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let (mut rest, mut digits) = (self.0, Vec::new());
        loop {
            let carry = rest.iter_mut().fold(0u16, |carry, b| {
                let n = carry << 8 | *b as u16;
                *b = (n / 10 & 255) as u8;
                n % 10
            });
            digits.push(b'0' + (carry & 15) as u8);
            if rest == [0; 32] {
                break;
            }
        }
        digits.iter().rev().try_for_each(|d| core::fmt::Write::write_char(f, *d as char))
    }
}
macro_rules! sized {
    ($(#[$doc:meta])* $name:ident, $n:expr) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name(alloc::rc::Rc<[u8]>);
        impl core::ops::Deref for $name {
            type Target = [u8];
            fn deref(&self) -> &[u8] { &self.0 }
        }
        impl Cbor for $name {
            fn read(r: &mut Reader) -> Read<Self> {
                let b = r.bytes()?;
                if b.len() == $n { Ok(Self(b.into())) } else { Err(Malformed) }
            }
            fn write(&self, out: &mut Vec<u8>) { write_bytes(out, self); }
        }
    };
}
sized!(/** An ML-DSA-65 public key. */ PublicKey, KEY_BYTES);
sized!(/** An ML-DSA-65 signature. */ Signature, SIGNATURE_BYTES);
