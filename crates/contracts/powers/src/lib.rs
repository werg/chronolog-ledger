//! Who may do what with an agent's purse, and in which state of it (Specs 22 & 29). How much goes is `runway`'s. Whose signature there is, and whom an entry
//! asked, the program sees to: it asks here for which parts a word counts. `proof/PowersProof.lean` proves its laws about this very source.
#![no_std]

/// Whose word it is.
pub enum Role {
    /// Whoever made it, and can take it back until they let it go.
    Owner,
    Agent,
    Guardian,
    Reviewer,
    Caretaker,
    Waker,
    /// Whom the agent named to follow it.
    Successor,
    /// Whom an order pays.
    Payee,
    /// Who was named for what is left at the end.
    Heir,
}
pub enum Life {
    Active,
    /// Asleep or hibernating.
    Resting,
    Retired,
}
pub struct Stand {
    /// Its owner let it go.
    pub sovereign: bool,
    pub life: Life,
    /// Its owner froze it, or its guardian's pause still runs.
    pub stopped: bool,
}
pub enum Act {
    /// Anything that pays or promises by the agent's own word, or says who follows it.
    Work,
    /// An order that the agent gave is paid in full. Anybody may bring it.
    Order,
    /// An order is settled for less than it says.
    PayLess,
    /// What was promised for a task is free again after its time.
    Reclaim,
    Freeze,
    /// Other limits, lists or roles, at once.
    Amend,
    /// Everything that isn't promised goes where its owner says.
    Kill,
    Graduate,
    Pause,
    /// By one alone. The agent and its reviewer may together, which the program sees to.
    Unpause,
    Propose,
    /// The word of whoever it belongs to.
    Approve,
    /// The word of whoever looks at it beside them.
    Review,
    Cancel,
    Enact,
    /// Whoever was named to follow takes over.
    Succeed,
    /// Its own log says that it has another key.
    Sync,
    Rest,
    Wake,
    /// The agent ends its work.
    Retire,
    /// Its owner ends it.
    Dismiss,
    /// What is left after the end is given out.
    WindDown,
}
/// Why something is closed to everybody.
pub enum Bar {
    /// It has no owner any more.
    Sovereign,
    Retired,
    Resting,
    Stopped,
    /// It hasn't ended.
    Working,
}

/// Whether the word of this one is enough for it.
pub fn may(s: &Stand, act: &Act, role: &Role) -> bool {
    match act {
        Act::Work | Act::Rest | Act::Retire => matches!(role, Role::Agent),
        Act::Order | Act::Enact | Act::Sync | Act::WindDown => true,
        Act::PayLess => matches!(role, Role::Agent | Role::Payee),
        Act::Reclaim => match role {
            Role::Agent | Role::Caretaker => true,
            Role::Owner => !s.sovereign,
            _ => false,
        },
        Act::Freeze | Act::Amend | Act::Kill | Act::Graduate | Act::Dismiss => match role {
            Role::Owner => !s.sovereign,
            _ => false,
        },
        Act::Pause | Act::Unpause => matches!(role, Role::Guardian),
        // To propose approves nothing
        Act::Propose => match role {
            Role::Owner => !s.sovereign,
            Role::Agent => matches!(s.life, Life::Active),
            Role::Guardian | Role::Reviewer => true,
            _ => false,
        },
        // An agent that somebody owns consents to nothing for itself, and silence is no consent
        Act::Approve => match role {
            Role::Owner => !s.sovereign,
            Role::Agent => s.sovereign && matches!(s.life, Life::Active),
            _ => false,
        },
        Act::Review => matches!(role, Role::Reviewer),
        Act::Cancel => match role {
            Role::Owner => !s.sovereign,
            Role::Agent => s.sovereign,
            Role::Guardian | Role::Reviewer => true,
            _ => false,
        },
        Act::Succeed => matches!(role, Role::Successor),
        Act::Wake => matches!(role, Role::Agent | Role::Waker),
    }
}
fn ended(s: &Stand) -> Option<Bar> {
    match s.life {
        Life::Retired => Some(Bar::Retired),
        _ => None,
    }
}
fn stopped(s: &Stand) -> Option<Bar> {
    match s.life {
        Life::Retired => Some(Bar::Retired),
        _ => {
            if s.stopped {
                Some(Bar::Stopped)
            } else {
                None
            }
        }
    }
}
fn at_work(s: &Stand) -> Option<Bar> {
    match s.life {
        Life::Retired => Some(Bar::Retired),
        Life::Resting => Some(Bar::Resting),
        Life::Active => {
            if s.stopped {
                Some(Bar::Stopped)
            } else {
                None
            }
        }
    }
}
/// What keeps everybody from it as things stand.
pub fn barred(s: &Stand, act: &Act) -> Option<Bar> {
    match act {
        Act::Work | Act::Order | Act::PayLess => at_work(s),
        // Whoever retires has everything paid out that isn't promised, so what stops payments stops that
        Act::Retire => stopped(s),
        Act::Freeze | Act::Kill => {
            if s.sovereign {
                Some(Bar::Sovereign)
            } else {
                None
            }
        }
        Act::Amend | Act::Graduate | Act::Dismiss => {
            if s.sovereign {
                Some(Bar::Sovereign)
            } else {
                ended(s)
            }
        }
        Act::Reclaim | Act::Cancel => None,
        Act::WindDown => match s.life {
            Life::Retired => None,
            _ => Some(Bar::Working),
        },
        Act::Pause | Act::Unpause | Act::Propose | Act::Approve | Act::Review | Act::Enact | Act::Succeed | Act::Sync | Act::Rest | Act::Wake => ended(s),
    }
}

/// Whether an amendment has every word it needs: that of whoever it belongs to, and of its reviewer where it has one.
pub fn agreed(holder: bool, has_reviewer: bool, reviewer: bool) -> bool {
    holder && (!has_reviewer || reviewer)
}
/// Whether an agent can be like that: one without an owner has to say who gets what is left, or it could only be itself.
pub fn settled(sovereign: bool, has_heir: bool) -> bool {
    !sovereign || has_heir
}
/// Who gets what is left at the end beside the shares. Never the agent. None: no agent is like that (`settled`).
pub fn rest_to(sovereign: bool, has_heir: bool) -> Option<Role> {
    if has_heir {
        Some(Role::Heir)
    } else if sovereign {
        None
    } else {
        Some(Role::Owner)
    }
}

/// What was said before and may still bind it.
pub struct Ties {
    /// Older proposals count no more, whoever approved them.
    pub since: u64,
    /// How many proposals there have been: the next one's number.
    pub proposals: u64,
    /// Whether somebody is named to follow the agent.
    pub successor: bool,
}
pub enum Turn {
    /// Its owner let it go.
    Graduated,
    /// It has another key.
    Key,
    /// It has another reviewer, or none.
    Reviewer,
}
/// What still binds it after that. `sovereign`: as it is when it happens.
pub fn after(t: Ties, sovereign: bool, turn: &Turn) -> Ties {
    match turn {
        Turn::Graduated | Turn::Reviewer => Ties { since: t.proposals, ..t },
        // Whoever had the old key may have named the next one, and approved for an agent that is its own
        Turn::Key => {
            if sovereign {
                Ties { since: t.proposals, proposals: t.proposals, successor: false }
            } else {
                Ties { successor: false, ..t }
            }
        }
    }
}
/// Whether that proposal still counts.
pub fn counts(t: &Ties, id: u64) -> bool {
    t.since <= id
}
