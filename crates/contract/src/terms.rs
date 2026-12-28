//! What an account for something set aside begins with (`crates/contracts/terms`): its words, for its program and for others that lay something in one, such as a
//! right of an account that may reserve.
use crate::{account::Period, names, record, Amount, Cbor, Id, Read, Reader};

names! { Kind { At = "at", For = "for", } }
record! {
    /// Until when others have it: a time, or so long from when it begins.
    Until { ms: u64 = "ms", kind: Kind = "kind", }
}
record! {
    /// At least `least` of `of` for each begun `per` of what is taken, or for the whole. `form`: paid into an account of this program that begins so.
    Price { form: Option<Box<Form>> = "as", of: Id = "of", per: Option<Amount> = "per", least: Amount = "least", }
}
record! {
    /// The first words of the account that a price is paid into, but for what the offer fills in. `payer`: its taker, and where alone it goes, is whoever pays.
    Form {
        to: Option<Id> = "to",
        bound: bool = "bound",
        payer: bool = "payer",
        price: Option<Price> = "price",
        until: Option<Until> = "until",
        from_ms: u64 = "fromMs",
        period: Option<Period> = "period",
        takers: Option<Vec<Id>> = "takers",
    }
}
record! {
    /// What it begins with, and so what its id stands for.
    Terms {
        of: Id = "of",
        to: Option<Id> = "to",
        bound: bool = "bound",
        owner: Id = "owner",
        price: Option<Price> = "price",
        until: Option<Until> = "until",
        amount: Amount = "amount",
        from_ms: u64 = "fromMs",
        period: Option<Period> = "period",
        takers: Option<Vec<Id>> = "takers",
        reference: Option<Id> = "reference",
    }
}
/// The form inside a price is read and written as it is.
impl Cbor for Box<Form> {
    fn read(r: &mut Reader) -> Read<Self> {
        Form::read(r).map(Box::new)
    }
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
}
