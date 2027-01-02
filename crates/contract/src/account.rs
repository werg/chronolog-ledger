//! The words by which an account about which several decide is asked (`crates/contracts/account`), for its program and for others that go by what it says.
use crate::{choice, plan_id, record, sha256, Amount, Give, Id, Want};
use std::rc::Rc;

record! {
    /// Somebody by their principal; another account, which is asked before this one and agrees; or an asset, such as the one unit of a key: then whoever
    /// has some of it free, and shows it by taking it from there.
    Member { who: Id = "who", weight: u64 = "weight" as "How much their word counts", }
}
record! { Group { members: Vec<Member> = "members", threshold: u64 = "threshold" as "So much has to agree", } }
record! { Rules {
    own: Group = "own" as "Those who decide",
    /// How long a change waits in which it can be stopped. 0: the members change what they like at once.
    wait_ms: u64 = "waitMs" as "How long a change waits in which it can be stopped" (span),
    /// Others who help: with the members they change anything at once, and alone they propose a change. So somebody gets back in who lost every device.
    helpers: Option<Group> = "helpers" as "Others who help to change the rules",
} }
record! { Pending { rules: Rules = "rules" as "The rules that are to come", ready_at_ms: u64 = "readyAtMs" as "When they can come" (time), } }

record! { Period { ms: u64 = "ms" as "How long a period is" (span), amount: Amount = "amount" as "At most so much in each", } }
record! {
    /// That what a right lets go may also be reserved: laid in a new account of `program` (`terms`) that only one payee takes from, the right's `to` where it
    /// names one, for `ms` at most. It counts when it is laid, and what comes back to the account gives nothing back to the limits.
    Holds { ms: u64 = "ms" as "For at most so long" (span), program: Id = "program" as "In an account of this program", }
}
record! {
    /// What the holder of a right may take.
    Terms {
        /// Of this asset. Or it's a name for something else that another program asks an agreement to, and then amounts count that.
        of: Id = "of" as "The asset" (asset),
        /// To whom alone.
        to: Option<Id> = "to" as "To nobody else",
        /// Whether what is taken by it may count as the price of something. If not, every give by it is owed.
        buys: bool = "buys" as "What is taken may count as a price",
        once: Option<Amount> = "once" as "At most so much at once" (sum "of"),
        /// How many more times it can be passed on, from one to the next.
        depth: u32 = "depth" as "How often it can be passed on",
        holds: Option<Holds> = "holds" as "May also be reserved",
        /// Whether it is about making some of the asset, which this account issues, and not about what lies in the account.
        mints: bool = "mints" as "It makes some of the asset",
        total: Option<Amount> = "total" as "At most so much in all" (sum "of"),
        from_ms: u64 = "fromMs" as "Not before" (time),
        /// None: anybody.
        holder: Option<Id> = "holder" as "Who holds the right",
        period: Option<Period> = "period" as "At most so much in each period",
        /// It ends when this time comes.
        until_ms: Option<u64> = "untilMs" as "Ends" (time),
    }
}
record! {
    /// The right that one comes from, and the entry that gave that: with another by the same name it has nothing to do.
    From { id: Id = "id" as "The right it comes from" (row "right/"), tx: Id = "tx" as "The entry that gave that right", }
}
record! { Taken { all: Amount = "all" as "In all", latest: Amount = "latest" as "In the latest period", period: u64 = "period" as "The latest period", } }
record! {
    Right {
        tx: Id = "tx" as "The entry that gave it",
        from: Option<From> = "from" as "The right it comes from",
        taken: Taken = "taken" as "What has been taken by it",
        terms: Terms = "terms" as "What it allows",
    }
}
record! { NewRight { id: Id = "id" as "The name of the right", terms: Terms = "terms" as "What it allows", } }
record! {
    /// Something that the account keeps: a document, a list, a name. Nothing goes by it here.
    Note { key: Rc<[u8]> = "key" as "Under this name" (text), value: Option<Rc<[u8]>> = "value" as "This is kept", }
}

record! {
    /// A plan that waits for its members' word, whole: so each of them sees what it is that they agree to.
    OpenBody {
        /// What the rules are told (`Own`), in its bytes.
        own: Rc<[u8]> = "own" as "What the rules are told",
        /// The deal without signers, statements and shows (`DealPlan`), in its bytes.
        plan: Rc<[u8]> = "plan" as "The plan",
    }
}
impl OpenBody {
    /// The name of the plan, as every contract is told it (`Question::plan`).
    pub fn id(&self) -> Id {
        plan_id(&self.plan, &sha256(&self.own))
    }
}
record! {
    /// What members said to a plan that has not gone in yet. It stands under `word/` and an id of its own, and theirs counts for just that one.
    OpenWord {
        /// The plan (`OpenBody`), in its bytes.
        body: Rc<[u8]> = "body" as "The plan that waits" (holds OpenBody),
        said: Vec<Id> = "said" as "Who agreed",
        /// Until then somebody can agree to it.
        until_ms: u64 = "untilMs" as "Until when they can agree" (time),
    }
}

record! {
    /// What an account begins with, and so what its id stands for: whoever takes one for theirs compares that. Whatever came later its members gave.
    Opening { notes: Vec<Note> = "notes" as "What the account keeps from the start", rules: Rules = "rules" as "Who decides", rights: Vec<NewRight> = "rights" as "Rights that others get from the start", }
}

choice! { Wish {
    /// Whatever its members decide. With nothing in it: they agree to the entry. `word`: where some of them left theirs for it (`OpenWord`).
    Act = "act" as "Agree to this entry as a member" { word: Option<Id> = "word" as "Together with what was said before" (row "word/"), gives: Vec<Give> = "gives" as "What the account gives", notes: Vec<Note> = "notes" as "What the account is to keep", wants: Vec<Want> = "wants" as "What the account has to get", rights: Vec<NewRight> = "rights" as "Rights that others get", ends: Vec<Id> = "revokes" as "Rights that end" (row "right/") },
    /// By a right. `uses`: so much of what isn't an asset.
    Take = "take" as "Take something by a right" { uses: Amount = "uses" as "So much of what is no asset", of: Id = "asset" as "The asset" (asset), gives: Vec<Give> = "gives" as "What is taken", right: Id = "right" as "The right" (row "right/") },
    /// The holder of a right passes on part of it. What is taken by the new one counts for both.
    Pass = "pass" as "Pass part of a right on" { right: NewRight = "right" as "The new right", of: Id = "source" as "The right it comes from" (row "right/") },
    /// Who holds a right ends one that came from it.
    End = "end" as "End a right that came from another" { by: Id = "above" as "The right above it" (row "right/"), id: Id = "right" as "The right that ends" (row "right/") },
    /// More members, at once: nobody loses a say by that.
    Join = "join" as "Add members at once" { members: Vec<Member> = "members" as "The new members" },
    Propose = "propose" as "Propose other rules" { rules: Rules = "rules" as "The rules that are to come" },
    Stop = "stop" as "Stop the rules that are to come" {},
    /// Anybody may, once its time has come.
    Finish = "finish" as "Bring in the rules that have waited long enough" {},
    /// One of them agrees to a plan that others are still to agree to (`OpenWord`). It goes in once enough of them have.
    Say = "say" as "Agree to a plan that waits for others" { plan: Rc<[u8]> = "plan" as "The plan, whole", word: Id = "word" as "The name under which it waits", until_ms: u64 = "untilMs" as "Until when others can agree" (time) },
    /// They don't any more. From its time on any of them may, and it is gone.
    Unsay = "unsay" as "Take back a word for a plan" { word: Id = "word" as "The plan that waits" (row "word/") },
    /// Other rules, at once. `word`: where some of them left theirs for it (`OpenWord`).
    /// Carrying this out drops every open word of the account, since those were agreed under the old rules.
    Change = "change" as "Change the rules at once" { word: Option<Id> = "word" as "Together with what was said before" (row "word/"), rules: Rules = "rules" as "The new rules", ends: Vec<Id> = "revokes" as "Rights that end" (row "right/") },
} }
