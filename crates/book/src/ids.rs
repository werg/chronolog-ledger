//! Ids and hash domains, over SHA-256, and amounts.
use crate::cbor::{encode, ensure, place, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use crate::record;
use crate::{sha256::hash, u256};
use alloc::{rc::Rc, vec::Vec};

pub type Id = [u8; 32];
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
/// The hash of a rules' part with nothing in it, which no entry writes out (`BookInput::told`).
pub const NOTHING_TOLD: Id = [
    0xe4, 0x55, 0xf6, 0x75, 0x87, 0x5a, 0xde, 0x9b, 0x72, 0xad, 0x31, 0x4e, 0x64, 0xb8, 0x19, 0xb6,
    0x74, 0x1e, 0x92, 0xf0, 0x4e, 0x87, 0x9f, 0x52, 0xe8, 0xb1, 0xcd, 0x97, 0x28, 0xa8, 0x6e, 0x37,
];
/// Transaction id (Spec 03 §2.1): `SHA-256("chronolog-ledger/tx/v3" || SHA-256(CBOR(deal)) || own_hash)`.
pub fn tx_id(deal_cbor: &[u8], own_hash: &Id) -> Id {
    Preimage::new("chronolog-ledger/tx/v3").raw(&sha256(deal_cbor)).raw(own_hash).hash()
}
/// Plan id (Spec 03 §2.1): `SHA-256("chronolog-ledger/plan/v2" || SHA-256(CBOR(deal without signers, statements, shows)) || own_hash)`.
pub fn plan_id(plan_cbor: &[u8], own_hash: &Id) -> Id {
    Preimage::new("chronolog-ledger/plan/v2").raw(&sha256(plan_cbor)).raw(own_hash).hash()
}
/// What a ledger's genesis is called, as if it were a transaction.
pub fn genesis_id(log: &Id, domain: &str) -> Id {
    Preimage::new("chronolog-ledger/genesis/v1").raw(log).framed(domain).hash()
}
record! {
    /// All that an account with a program begins with: the program, a salt that sets two equal ones apart, and what the program is told then (Spec 28 §13.4).
    First { salt: Id = "salt", input: Rc<[u8]> = "input", program: Id = "program", }
}
/// What an account with a program is called, by all that it begins with. So its id is known before it begins, and whoever begins it can choose nothing in it.
pub fn account_id(first: &First) -> Id {
    prefixed("chronolog-ledger/account", &encode(first))
}
/// The row that take `index` of a transition lays.
pub fn row_id(tx: &Id, index: u32) -> Id {
    Preimage::new("chronolog-ledger/row/v1").raw(tx).index(index).hash()
}
/// Lane `lane` of the row that take `index` of a transition lays (`lanes = Some(k)`).
pub fn lane_row_id(tx: &Id, index: u32, lane: u32) -> Id {
    Preimage::new("chronolog-ledger/lane-row/v1").raw(tx).index(index).index(lane).hash()
}
/// What a unit of a collection is called in rows: an asset of which there is one.
pub fn unit_id(collection: &Id, unit: &Id) -> Id {
    marked(prefixed("chronolog-ledger/unit/v1", &[*collection, *unit].concat()), can_freeze(collection))
}
/// An asset's id with its last bit set if somebody can freeze what others have of it, and clear if nobody ever can.
pub fn marked(mut id: Id, freezable: bool) -> Id {
    id[31] = id[31] & !1 | u8::from(freezable);
    id
}
/// Whether somebody can freeze what others have of this, if it is an asset at all.
pub fn can_freeze(what: &Id) -> bool {
    what[31] & 1 == 1
}
/// Whether `owner` is frozen in this asset has a topic of its own (`frozen/<id>`), written by rules alone.
pub fn frozen_id(owner: &Id, what: &Id) -> Id {
    prefixed("chronolog-ledger/frozen/v1", &[*owner, *what].concat())
}
/// Who an asset is where it gives and takes back what there is of it. It can never be the id of a key.
pub fn asset_principal(asset: &Id) -> Id {
    prefixed("chronolog-ledger/asset-principal/v2", asset)
}
/// The type of a statement, by its name.
pub fn statement_type(name: &str) -> Id {
    Preimage::new("chronolog-ledger/statement-type/v1").framed(name).hash()
}
/// What a required signer signs.
pub fn signed_payload(log: &Id, domain: &str, tx: &Id) -> Id {
    Preimage::new("chronolog-ledger/tx-sig/v1").raw(log).framed(domain).raw(tx).hash()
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

/// Where a ledger stands: the name of a topic in Chronolog's tree, or `/` for the root of its log.
/// At most 256 bytes: Chronolog makes no longer name than 512, and the ledger's own topics below it add some 150.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainId(Rc<str>);
impl DomainId {
    pub fn new(id: &str) -> Read<Self> {
        let part = |p: &str| (1..=64).contains(&p.len()) && p != "." && p != ".." && p.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b));
        ensure(id == "/" || id.len() <= 256 && id.split('/').all(part))?;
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
sized!(/** An ML-DSA-65 signature. */ Signature, SIGNATURE_BYTES);
