//! Ids and hash domains, over SHA-256, and amounts.
use crate::cbor::{ensure, head, place, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use alloc::{rc::Rc, vec::Vec};
use crate::{sha256::hash, u256};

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
/// What a ledger's genesis is called, as if it were a transaction.
pub fn genesis_id(log: &Id, domain: &str) -> Id {
    Preimage::new("chronolog-ledger/genesis/v1").raw(log).framed(domain).hash()
}
/// The thing that begins with ask `index` of a transition.
pub fn thing_id(tx: &Id, index: u32) -> Id {
    Preimage::new("chronolog-ledger/thing/v1").raw(tx).index(index).hash()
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
/// An asset's id with its last bit set if somebody can freeze what others have of it, and clear if nobody ever can. So whoever has the id knows, wherever they are.
pub fn marked(mut id: Id, freezable: bool) -> Id {
    id[31] = id[31] & !1 | u8::from(freezable);
    id
}
/// Whether somebody can freeze what others have of this, if it is an asset at all.
pub fn can_freeze(what: &Id) -> bool {
    what[31] & 1 == 1
}
/// Whether `owner` is frozen in this asset has a topic of its own, which only the asset's freezer ever writes. So nobody waits there for anybody else.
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
/// The name of laws: the way out that they name, and the hash of all the rest.
pub fn laws_id(exit: &Id, rest: &Id) -> Id {
    prefixed("chronolog-ledger/laws/v1", &[*exit, *rest].concat())
}
/// The topic id of a law-governed program's admission row: `admitted/<hash of laws and module>`.
pub fn admitted_id(laws: &Id, module: &Id) -> Id {
    prefixed("chronolog-ledger/admitted/v1", &[*laws, *module].concat())
}
/// The topic of a member of the log, by the number of their seat there.
pub fn member_id(seat: u32) -> Id {
    Preimage::new("chronolog-ledger/member/v1").index(seat).hash()
}
/// Anti-copying commit hash for a checker's proof-check run (`Spec 17 §6`).
pub fn admit_commit(laws: &Id, module: &Id, proof: &Id, checker: &Id, marks: &Id) -> Id {
    Preimage::new("chronolog-ledger/admit-commit/v1").raw(laws).raw(module).raw(proof).raw(checker).raw(marks).hash()
}
/// What a required signer signs.
pub fn signed_payload(log: &Id, domain: &str, tx: &Id) -> Id {
    Preimage::new("chronolog-ledger/tx-sig/v1").raw(log).framed(domain).raw(tx).hash()
}
/// What somebody signs who pays for an entry of somebody else (`fees::Agreed`).
pub fn fee_payload(log: &Id, domain: &str, tx: &Id, most: &Amount, number: u64) -> Id {
    Preimage::new("chronolog-ledger/fee/v1").raw(log).framed(domain).raw(tx).raw(&most.0).raw(&number.to_be_bytes()).hash()
}
/// Chronolog's content address of bytes that link nothing: how a program is named.
pub fn content_ref(bytes: &[u8]) -> Id {
    let mut node = Vec::with_capacity(bytes.len() + 8);
    head(&mut node, 4, 2);
    write_bytes(&mut node, bytes);
    head(&mut node, 4, 0);
    Preimage::new("").framed("chronolog/cas/v1").raw(&[0]).raw(&node).hash()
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
sized!(/** An ML-DSA-65 signature. */ Signature, SIGNATURE_BYTES);
