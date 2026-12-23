//! Ids and hash domains, over SHA-256, and amounts.
use crate::cbor::{ensure, head, place, write_bytes, write_text, Cbor, Malformed, Read, Reader};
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
/// What a ledger's genesis is called, as if it were a transaction.
pub fn genesis_id(log: &Id, domain: &str) -> Id {
    Preimage::new("chronolog-ledger/genesis/v1").raw(log).framed(domain).hash()
}
pub fn fresh_object_id(tx: &Id, index: u32) -> Id {
    Preimage::new("chronolog-ledger/obj/v1").raw(tx).index(index).hash()
}
/// The row that take `index` of a transition lays.
pub fn row_id(tx: &Id, index: u32) -> Id {
    Preimage::new("chronolog-ledger/row/v1").raw(tx).index(index).hash()
}
/// What a unit of a collection is called in rows: an asset of which there is one.
pub fn unit_id(collection: &Id, unit: &Id) -> Id {
    prefixed("chronolog-ledger/unit/v1", &[*collection, *unit].concat())
}
/// Who an asset is where it gives and takes back what there is of it. Like that of an object, it can never be the id of a key.
pub fn asset_principal(asset: &Id) -> Id {
    field_hash("chronolog-ledger/asset-principal/v1", |out| asset.write(out))
}
/// What a required signer signs.
pub fn signed_payload(log: &Id, domain: &str, tx: &Id) -> Id {
    Preimage::new("chronolog-ledger/tx-sig/v1").raw(log).framed(domain).raw(tx).hash()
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
/// Chronolog's id of the effect that a request writes in a slot. `request` is its hash there.
pub fn effect_id(request: &Id, slot: &str) -> Id {
    let mut out = Vec::new();
    head(&mut out, 5, 2);
    write_text(&mut out, "kind");
    write_text(&mut out, "effect");
    write_text(&mut out, "value");
    head(&mut out, 5, 3);
    write_text(&mut out, "slot");
    write_text(&mut out, slot);
    write_text(&mut out, "request");
    write_text(&mut out, &hex(request));
    write_text(&mut out, "generation");
    head(&mut out, 0, 0);
    Preimage::new("").framed("chronolog/interpretation/v1").raw(&[0]).raw(&out).hash()
}
pub fn hex(b: &[u8]) -> alloc::string::String {
    b.iter().flat_map(|b| [b >> 4, b & 15]).map(|n| char::from_digit(n as u32, 16).unwrap_or('0')).collect()
}
pub fn unhex(s: &str) -> Option<Id> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let bytes: Option<Vec<u8>> = s.as_bytes().chunks(2).map(|two| Some(digit(two[0])? << 4 | digit(*two.get(1)?)?)).collect();
    bytes?.try_into().ok()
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
    pub fn from_u128(n: u128) -> Self {
        let mut all = [0; 32];
        all[16..].copy_from_slice(&n.to_be_bytes());
        Self(all)
    }
    /// Whether it is below 2^128, as all that there is of an asset has to be.
    pub fn is_u128(&self) -> bool {
        self.0[..16] == [0; 16]
    }
    /// What is left of it below 2^128.
    pub fn low(&self) -> u128 {
        self.0[16..].iter().fold(0, |n, b| n << 8 | u128::from(*b))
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
