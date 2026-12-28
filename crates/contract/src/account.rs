//! The words by which an account about which several decide is asked (`crates/contracts/account`), for its program and for others that go by what it says.
use crate::{choice, decode, plan_id, record, sha256, Amount, Gets, Gives, Id, Mine, Question};
use std::rc::Rc;

record! {
    /// Somebody by their principal; another account of this program, which is asked before this one; or an asset, such as the one unit of a key: then whoever
    /// has some of it free, and shows it by taking it from there.
    Member { who: Id = "who", weight: u64 = "weight", }
}
record! { Group { members: Vec<Member> = "members", threshold: u64 = "threshold", } }
record! { Rules {
    own: Group = "own",
    /// How long a change waits in which it can be stopped. 0: the members change what they like at once.
    wait_ms: u64 = "waitMs",
    /// Others who help: with the members they change anything at once, and alone they propose a change. So somebody gets back in who lost every device.
    helpers: Option<Group> = "helpers",
} }
record! { Pending { rules: Rules = "rules", ready_at_ms: u64 = "readyAtMs", } }

record! { Period { ms: u64 = "ms", amount: Amount = "amount", } }
record! {
    /// What the holder of a right may take.
    Terms {
        /// Of this asset. Or it's a name for something else that another program asks an agreement to, and then amounts count that.
        of: Id = "of",
        /// To whom alone.
        to: Option<Id> = "to",
        once: Option<Amount> = "once",
        /// How many more times it can be passed on, from one to the next.
        depth: u32 = "depth",
        /// Whether it is about making some of the asset, which this account issues, and not about what lies in the account.
        mints: bool = "mints",
        total: Option<Amount> = "total",
        from_ms: u64 = "fromMs",
        /// None: anybody.
        holder: Option<Id> = "holder",
        period: Option<Period> = "period",
        /// It ends when this time comes.
        until_ms: Option<u64> = "untilMs",
    }
}
record! {
    /// The right that one comes from, and the entry that gave that: with another by the same name it has nothing to do.
    From { id: Id = "id", tx: Id = "tx", }
}
record! { Taken { all: Amount = "all", latest: Amount = "latest", period: u64 = "period", } }
record! {
    Right {
        tx: Id = "tx",
        from: Option<From> = "from",
        taken: Taken = "taken",
        terms: Terms = "terms",
        /// Whether the account's members gave it, or it comes from one that they gave. Anybody can begin an account for others and write a right of
        /// their own into it: whoever takes an account for theirs, and puts money there, goes by this.
        agreed: bool = "agreed",
    }
}
record! { NewRight { id: Id = "id", terms: Terms = "terms", } }
record! {
    /// Something that the account keeps: a document, a list, a name. Nothing goes by it here.
    Note { key: Rc<[u8]> = "key", value: Option<Rc<[u8]>> = "value", }
}

record! {
    /// A plan that waits for its members' word, whole: so each of them sees what it is that they agree to.
    OpenBody {
        /// What the rules are told (`Own`), in its bytes.
        own: Rc<[u8]> = "own",
        /// The deal without signers, statements and shows (`DealPlan`), in its bytes.
        plan: Rc<[u8]> = "plan",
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
        body: Rc<[u8]> = "body",
        said: Vec<Id> = "said",
        /// Until then somebody can agree to it.
        until_ms: u64 = "untilMs",
    }
}

choice! { Wish {
    /// It begins.
    Begin = "begin" { notes: Vec<Note> = "notes", rules: Rules = "rules", rights: Vec<NewRight> = "rights" },
    /// Whatever its members decide. With nothing in it: they agree to the entry. `word`: where some of them left theirs for it (`OpenWord`).
    Act = "act" { word: Option<Id> = "word", gives: Vec<Gives> = "gives", notes: Vec<Note> = "notes", wants: Vec<Gets> = "wants", rights: Vec<NewRight> = "rights", ends: Vec<Id> = "revokes" },
    /// By a right. `uses`: so much of what isn't an asset.
    Take = "take" { uses: Amount = "uses", of: Id = "asset", gives: Vec<Gives> = "gives", right: Id = "right" },
    /// The holder of a right passes on part of it. What is taken by the new one counts for both.
    Pass = "pass" { right: NewRight = "right", of: Id = "source" },
    /// Who holds a right ends one that came from it.
    End = "end" { by: Id = "above", id: Id = "right" },
    /// More members, at once: nobody loses a say by that.
    Join = "join" { members: Vec<Member> = "members" },
    Propose = "propose" { rules: Rules = "rules" },
    Stop = "stop" {},
    /// Anybody may, once its time has come.
    Finish = "finish" {},
    /// One of them agrees to a plan that others are still to agree to (`OpenWord`). It goes in once enough of them have.
    Say = "say" { plan: Rc<[u8]> = "plan", word: Id = "word", until_ms: u64 = "untilMs" },
    /// They don't any more. From its time on any of them may, and it is gone.
    Unsay = "unsay" { word: Id = "word" },
    /// Other rules, at once.
    Change = "change" { rules: Rules = "rules", ends: Vec<Id> = "revokes" },
} }

/// Whether the account's members agree to the entry in which they are asked so. That somebody takes by a right, or passes one on, is no word of theirs.
pub fn agrees(input: &[u8]) -> bool {
    matches!(decode::<Wish>(input), Ok(Wish::Act { .. } | Wish::Change { .. }))
}
/// Whether somebody agrees to the entry: they sign it (visible to this contract in `mine.signers`), or it asks their account so.
pub fn says(q: &Question, mine: &Mine, who: &Id) -> bool {
    mine.signers.contains(who) || q.asks.iter().any(|a| a.thing == *who && agrees(&a.input))
}
