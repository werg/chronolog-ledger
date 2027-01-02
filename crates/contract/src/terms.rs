//! What an account for something set aside begins with (`crates/contracts/terms`): its words, for its program and for others that lay something in one, such as a
//! right of an account that may reserve.
use crate::{account::Period, names, record, Amount, Id};

names! { Kind { At = "at" as "At this time", For = "for" as "For so long", } }
record! {
    /// Until when others have it: a time, or so long from when it begins.
    Until { ms: u64 = "ms" as "Milliseconds, as the kind says", kind: Kind = "kind", }
}
record! {
    /// At least `least` of `of` for each begun `per` of what is taken, or for the whole. `form`: paid into an account of this program that begins so.
    Price { form: Option<Box<Form>> = "as" as "Paid into an account of this program that begins so", of: Id = "of" as "The asset that is asked for" (asset), per: Option<Amount> = "per" as "For each begun part of what is taken, of this size", least: Amount = "least" as "At least so much" (sum "of"), }
}
record! {
    /// The first words of the account that a price is paid into, but for what the offer fills in. `payer`: its taker, and where alone it goes, is whoever pays.
    Form {
        to: Option<Id> = "to" as "The only place it goes to",
        bound: bool = "bound" as "The owner has no say until it ends",
        payer: bool = "payer" as "Its taker is whoever pays",
        price: Option<Price> = "price" as "What is asked for it",
        until: Option<Until> = "until" as "Until when it holds",
        from_ms: u64 = "fromMs" as "Not before" (time),
        period: Option<Period> = "period" as "At most so much in each period",
        takers: Option<Vec<Id>> = "takers" as "Who may take it",
    }
}
record! {
    /// What it begins with, and so what its id stands for.
    Terms {
        of: Id = "of" as "The asset" (asset),
        to: Option<Id> = "to" as "The only place it goes to",
        bound: bool = "bound" as "The owner has no say until it ends",
        owner: Id = "owner" as "Whose it is, and who gets back what is left",
        price: Option<Price> = "price" as "What is asked for it",
        until: Option<Until> = "until" as "Until when it holds",
        amount: Amount = "amount" as "How much is set aside" (sum "of"),
        from_ms: u64 = "fromMs" as "Not before" (time),
        period: Option<Period> = "period" as "At most so much in each period",
        takers: Option<Vec<Id>> = "takers" as "Who may take it",
        reference: Option<Id> = "reference" as "The name by which an app knows it",
    }
}
