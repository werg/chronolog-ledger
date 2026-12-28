//! What an entry of the log carries (Spec 03 §2.1).
use crate::freezing::{Freeze, Holder};
use book::ids::{Id, Signature};
use book::types::NeedsBelow;
use book::record;
use alloc::{rc::Rc, vec::Vec};

record! {
    /// The book that stands from when another one was announced until that takes its place, and what it said that it needs.
    OtherBook { needs: NeedsBelow = "needs", program: Id = "program", }
}
record! {
    /// What the money book is asked (Spec 03 §2.1).
    Below {
        fuel: u32 = "fuel",
        input: Rc<[u8]> = "input",
        /// None: the book that the rules name, of which they know what it needs (`deal::needs_in_all`).
        other: Option<OtherBook> = "other",
    }
}

record! {
    /// Rules' own part of an entry, opaque to `book` and vaults (`own = SHA-256(CBOR(Own))`, Spec 03 §2.1).
    /// `book`: it announces the money book that the rules name, which takes the place of the one that stands from `book_from` of their config on (Spec 05 §5).
    #[derive(Default)]
    Own {
        book: bool = "book",
        rules: Option<Id> = "rules",
        freezes: Vec<Freeze> = "freezes",
        holders: Vec<Holder> = "holders",
    }
}

impl Own {
    /// How many rows it makes the rules look at.
    pub fn rows(&self) -> usize {
        self.freezes.len() + self.holders.len() + usize::from(self.book)
    }
}

record! {
    /// What a log entry's payload carries (Spec 03 §2.1). `signatures`: one for each of the deal's signers, but for whoever writes the entry.
    Payload {
        /// None: the rules are told nothing, which has no other form.
        own: Option<Rc<[u8]>> = "own",
        book: Below = "book",
        signatures: Vec<Option<Signature>> = "signatures",
    }
}
