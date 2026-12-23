//! Capabilities: who may spend, mint, burn, act and revoke, and how much of each is left.
use crate::accounts::{Guarded, Touched};
use crate::conservation::{strictly_sorted, sum, Definitions};
use crate::ids::{object_principal, Amount, Id};
use crate::state::{refuse, require, Fault, OrRefuse, Rule, State, Stop};
use crate::types::{
    CapRef, Capability, CapabilitySpec, Definition, Direction, GrantRecord, Identity, IntentBody, ProposedObject, Revocation, SupplyPolicy,
    Target, TargetKind, Use, VersionedObject, MAX_DELEGATION_DEPTH,
};
use alloc::{rc::Rc, vec::Vec};

pub const MAX_ACTS: usize = 16;
pub const MAX_SCOPE_BYTES: usize = 64;
const MAX_NAMED: usize = 16;

/// An exercised power to act, as predicates see it.
pub struct Act<'a> {
    pub spec: &'a CapabilitySpec,
    pub holder: Option<Id>,
    pub target: Target,
    pub amount: Amount,
}
/// An object that carries a capability.
#[derive(Clone, Copy)]
struct Holder<'a> {
    object: &'a VersionedObject,
    capability: &'a Capability,
}
impl<'a> Holder<'a> {
    fn of(o: Option<&'a VersionedObject>) -> Rule<Self> {
        let held = o.and_then(|object| Some(Self { object, capability: object.capability.as_ref()? }));
        held.or_refuse("capability:not_found")
    }
    /// The capability and every ancestor of it.
    fn line(&self) -> impl Iterator<Item = Granted> + 'a {
        let giver = self.capability.giver;
        core::iter::once(&self.object.object_id).chain(&self.capability.lineage).map(move |id| (giver, *id))
    }
}

/// A capability by whoever gave the first of its line, and its id.
type Granted = (Id, Id);

/// The grant records one transition reads and changes. Revocations come first, then uses; a use counts
/// against the capability and every ancestor, summed over the transition before the check.
pub struct Grants<'a> {
    state: State<'a>,
    effective_time_ms: u64,
    pub changed: Vec<(Granted, GrantRecord)>,
    charges: Vec<(Granted, Amount)>,
}
impl<'a> Grants<'a> {
    pub fn new(state: State<'a>, effective_time_ms: u64) -> Self {
        Self { state, effective_time_ms, changed: Vec::new(), charges: Vec::new() }
    }
    fn record(&self, of: &Granted) -> Rule<GrantRecord> {
        match self.changed.iter().find(|(x, _)| x == of) {
            Some((_, g)) => Ok(g.clone()),
            None => self.state.grant(&of.0, &of.1)?.or_refuse("capability:not_found"),
        }
    }
    fn change(&mut self, of: Granted, g: GrantRecord) {
        match self.changed.iter_mut().find(|(x, _)| *x == of) {
            Some(row) => row.1 = g,
            None => self.changed.push((of, g)),
        }
    }
    /// `may` holds for the signers, and for the guarded objects whose predicates will be asked.
    fn revoke(&mut self, Revocation { id, giver }: &Revocation, may: impl Fn(&Id) -> bool) -> Rule<()> {
        let g = self.record(&(*giver, *id))?;
        require(!g.revoked, "capability:revoked")?;
        let mut allowed = false;
        for x in core::iter::once(id).chain(&g.lineage) {
            allowed = may(&self.record(&(*giver, *x))?.revoker);
            if allowed {
                break;
            }
        }
        require(allowed, "capability:revoker_unsigned")?;
        self.change((*giver, *id), GrantRecord { revoked: true, ..g });
        Ok(())
    }
    fn require_live(&self, o: Holder) -> Rule<()> {
        for of in o.line() {
            require(!self.record(&of)?.revoked, "capability:revoked")?;
        }
        Ok(())
    }
    fn charge(&mut self, o: Holder, amount: Amount) -> Rule<()> {
        require(amount > Amount::ZERO, "capability:zero_amount")?;
        for of in o.line() {
            match self.charges.iter_mut().find(|(x, _)| *x == of) {
                Some((_, n)) => *n = sum(*n, amount)?,
                None => self.charges.push((of, amount)),
            }
        }
        Ok(())
    }
    /// Check every charge against its record's limits and count it, in the order first charged.
    fn settle(&mut self) -> Rule<()> {
        for (of, amount) in core::mem::take(&mut self.charges) {
            let mut g = self.record(&of)?;
            // Counted only against a total: whoever acts names any amount, and must not fill a counter nothing bounds
            g.used = if g.limits.total.is_some() { sum(g.used, amount)? } else { Amount::ZERO };
            let now = match &g.limits.period {
                Some(p) => self.effective_time_ms.checked_div(p.length_ms).ok_or(Stop::Fault(Fault::State("grants")))?,
                None => 0,
            };
            require(now >= g.period, "capability:period_closed")?;
            let before = if now == g.period { g.used_in_period } else { Amount::ZERO };
            g.used_in_period = if g.limits.period.is_some() { sum(before, amount)? } else { Amount::ZERO };
            g.period = now;
            let within = g.limits.per_tx.is_none_or(|n| amount <= n)
                && g.limits.total.is_none_or(|n| g.used <= n)
                && g.limits.period.as_ref().is_none_or(|p| g.used_in_period <= p.amount);
            require(within, "capability:quantitative_exceeded")?;
            self.change(of, g);
        }
        Ok(())
    }
    fn issue(&mut self, id: &Id, c: &Capability, revoker: Id) {
        self.change((c.giver, *id), issued(c, revoker));
    }
}
/// The most that one transaction at this time can still use of a capability, whose records these are with those of its ancestors. None without a limit.
pub fn left(line: &[GrantRecord], at_ms: u64) -> Option<Amount> {
    let of = |g: &GrantRecord| {
        let rest = |limit: Amount, used| limit.minus(used).unwrap_or(Amount::ZERO);
        let period = g.limits.period.as_ref().map(|p| match at_ms.checked_div(p.length_ms) {
            Some(now) if now > g.period => p.amount,
            Some(now) if now == g.period => rest(p.amount, g.used_in_period),
            _ => Amount::ZERO,
        });
        let gone = g.revoked.then_some(Amount::ZERO);
        [gone, g.limits.per_tx, g.limits.total.map(|n| rest(n, g.used)), period].into_iter().flatten().min()
    };
    line.iter().filter_map(of).min()
}
/// The record of a capability nobody has used.
pub fn issued(c: &Capability, revoker: Id) -> GrantRecord {
    GrantRecord {
        used: Amount::ZERO,
        limits: c.limits.clone(),
        period: 0,
        lineage: c.lineage.clone(),
        revoked: false,
        revoker,
        used_in_period: Amount::ZERO,
    }
}

/// The object whose predicate answers for revoking `id`: the nearest that granted or passed on it or an
/// ancestor. None when a signer may revoke it.
pub fn revoking_object<'a>(state: &State, Revocation { id, giver }: &Revocation, signers: &[Id], guarded: &Guarded<'a>) -> Rule<Option<&'a VersionedObject>> {
    let own = state.grant(giver, id)?;
    let mut revokers: Vec<Id> = own.iter().map(|g| g.revoker).collect();
    for x in own.iter().flat_map(|g| &g.lineage) {
        revokers.extend(state.grant(giver, x)?.map(|g| g.revoker));
    }
    if revokers.iter().any(|r| signers.contains(r)) {
        return Ok(None);
    }
    Ok(revokers.iter().find_map(|r| guarded.by(r)))
}
/// The object in whose name an output's capability is granted: a new root allowance or power to act, by its
/// grantor's accounts.
pub fn granting_object<'a>(o: &ProposedObject, guarded: &Guarded<'a>) -> Option<&'a VersionedObject> {
    let c = o.capability.as_ref()?;
    if o.identity != (Identity::Fresh {}) || !c.lineage.is_empty() {
        return None;
    }
    guarded.by(c.spec.grantor()?)
}

/// The static shape of a proposed capability.
pub fn check_shape(c: &Capability) -> Rule<()> {
    let some_of = |n: &Option<Amount>| *n != Some(Amount::ZERO);
    let named = |ids: &[Id]| ids.len() <= MAX_NAMED && strictly_sorted(ids);
    let ok = c.lineage.len() <= MAX_DELEGATION_DEPTH as usize
        && some_of(&c.limits.total)
        && some_of(&c.limits.per_tx)
        && c.limits.period.as_ref().is_none_or(|p| p.length_ms > 0 && p.amount > Amount::ZERO)
        && match &c.spec {
            CapabilitySpec::Act { scope, .. } => (1..=MAX_SCOPE_BYTES).contains(&scope.len()),
            s => !s.resources().is_empty() && named(s.resources()),
        }
        && match &c.spec {
            CapabilitySpec::Spend { recipients: Some(to), .. } => named(to),
            _ => true,
        };
    require(ok, "capability:malformed")
}

/// What needs a capability because its owner did not sign: a resource of an input, or a withdrawal.
#[derive(PartialEq)]
enum Need {
    Input(usize, Id),
    Withdrawal(usize),
}

/// What a transition is made of, once its references are read.
pub struct Parts<'a> {
    pub body: &'a IntentBody,
    pub inputs: &'a [VersionedObject],
    pub refs: &'a [VersionedObject],
    /// The outputs as objects.
    pub outputs: &'a [VersionedObject],
    /// The first ones are those withdrawn from, in the intent's order.
    pub accounts: &'a [Touched<'a>],
    pub guarded: &'a Guarded<'a>,
    pub definitions: &'a Definitions<'a>,
    pub effective_time_ms: u64,
}
impl<'a> Parts<'a> {
    fn signs(&self, id: &Id) -> bool {
        self.body.signers.contains(id)
    }
    fn find(&self, r: &CapRef) -> Rule<Holder<'a>> {
        let cap = Holder::of(self.inputs.iter().chain(self.refs).find(|o| o.object_id == r.object_id && o.version == r.version))?;
        require(cap.capability.giver == r.giver, "capability:not_found")?;
        Ok(cap)
    }
    /// Held, within its time and authority bounds, and not revoked, nor any ancestor of it. A capability is
    /// held by a signer who owns it, or by the predicate that guards it when the transition consumes it.
    fn require_usable(&self, o: Holder, grants: &Grants) -> Rule<()> {
        let (c, t, cut) = (o.capability, &o.capability.temporal, self.body.cut_ms);
        let held = match o.object.ownership.principal() {
            Some(p) => self.signs(p),
            None => o.object.ownership.program().is_some() && self.inputs.iter().any(|x| x.object_id == o.object.object_id),
        };
        require(held, "capability:not_held")?;
        let current = t.valid_from_ms.is_none_or(|n| self.effective_time_ms >= n)
            && t.expires_at_ms.is_none_or(|n| self.effective_time_ms <= n)
            && t.expires_at_cut_ms.is_none_or(|n| cut <= n);
        require(current, "capability:expired")?;
        require(cut >= c.min_cut_ms, "capability:stale_authority")?;
        grants.require_live(o)
    }
    fn exercise(&self, o: Holder, amount: Amount, grants: &mut Grants) -> Rule<()> {
        self.require_usable(o, grants)?;
        grants.charge(o, amount)
    }

    /// Every withdrawal has its account owner's signature, a named use of a capability to spend, or, from a
    /// guarded object's account, that object read or consumed, so its predicate judges it. Every input is
    /// spent by its owner's signature, its predicate or named uses; every mint and burn names its
    /// capability. A guarded object revokes as a signer does, and its predicate judges that too. Revokes,
    /// charges `grants` and returns the acts predicates see.
    pub fn authorize(&self, grants: &mut Grants) -> Rule<Vec<Act<'a>>> {
        let b = self.body;
        for r in &b.revocations {
            grants.revoke(r, |who| self.signs(who) || self.guarded.by(who).is_some())?;
        }
        let mut acts = Vec::new();
        let mut needed: Vec<(Need, Amount)> = Vec::new();
        for (i, o) in self.inputs.iter().enumerate() {
            if o.ownership.principal().is_none_or(|p| self.signs(p)) {
                continue;
            }
            require(!o.resources.is_empty() && o.capability.is_none(), "auth:missing_owner_signature")?;
            needed.extend(o.resources.iter().map(|r| (Need::Input(i, r.resource_id), r.quantity())));
        }
        for (i, w) in b.withdrawals.iter().enumerate() {
            if self.accounts[i].object.is_none() && !self.signs(&w.principal) {
                needed.push((Need::Withdrawal(i), w.amount));
            }
        }
        for u in &b.uses {
            let cap = self.find(&u.capability)?;
            let (need, owner, resource) = match &u.what {
                Use::Act { target, amount } => {
                    acts.push(self.act(cap, target, *amount, acts.len(), grants)?);
                    continue;
                }
                Use::Spend { input, resource_id } => {
                    let i = *input as usize;
                    (Need::Input(i, *resource_id), self.inputs.get(i).and_then(|o| o.ownership.principal()), *resource_id)
                }
                Use::Withdraw { withdrawal } => {
                    let w = b.withdrawals.get(*withdrawal as usize);
                    (Need::Withdrawal(*withdrawal as usize), w.map(|w| &w.principal), w.map_or([0; 32], |w| w.resource_id))
                }
            };
            let at = needed.iter().position(|(n, _)| *n == need).or_refuse("capability:unneeded_use")?;
            let CapabilitySpec::Spend { grantor, resources, recipients } = &cap.capability.spec else {
                return refuse("capability:scope_violation");
            };
            require(owner == Some(grantor) && resources.contains(&resource), "capability:scope_violation")?;
            if let Some(to) = recipients {
                let stays = b.outputs.iter().filter(|o| o.resources.iter().any(|r| r.resource_id == resource)).all(|o| {
                    o.ownership.principal().is_some_and(|p| to.contains(p) || p == grantor)
                });
                require(stays && !b.deltas.iter().any(|d| d.entry.resource_id == resource), "capability:scope_violation")?;
            }
            let (_, amount) = needed.swap_remove(at);
            self.exercise(cap, amount, grants)?;
        }
        require(needed.is_empty(), "auth:missing_owner_signature")?;
        for d in &b.deltas {
            let id = &d.entry.resource_id;
            let Some(r) = &d.capability else {
                // The issuer signs a definition; its first supply needs no capability, nor does a supply its predicate decides
                let first = d.direction == Direction::Mint && self.definitions.is_new(id);
                let free = first || self.definitions.get(id)?.is_some_and(|d| d.supply_policy == SupplyPolicy::Predicate);
                require(free, "capability:not_found")?;
                continue;
            };
            let cap = self.find(r)?;
            let allowed = match (&cap.capability.spec, d.direction) {
                (CapabilitySpec::Mint { resources }, Direction::Mint) | (CapabilitySpec::Burn { resources }, Direction::Burn) => resources.contains(id),
                _ => false,
            };
            require(allowed, "capability:scope_violation")?;
            self.exercise(cap, d.entry.quantity(), grants)?;
        }
        grants.settle()?;
        Ok(acts)
    }
    fn act(&self, cap: Holder<'a>, target: &Target, amount: Amount, before: usize, grants: &mut Grants) -> Rule<Act<'a>> {
        let i = target.index as usize;
        let on = match target.kind {
            TargetKind::Input => self.inputs.get(i).map(|o| Some(o.object_id)),
            TargetKind::Output => self.outputs.get(i).map(|o| Some(o.object_id)),
            TargetKind::Withdrawal if i < self.body.withdrawals.len() => self.accounts[i].object.map(|o| Some(o.object_id)),
            TargetKind::ResourceDelta if i < self.body.deltas.len() => Some(None),
            _ => None,
        };
        let on = on.filter(|_| before < MAX_ACTS).or_refuse("intent:malformed_inputs")?;
        let spec = &cap.capability.spec;
        let CapabilitySpec::Act { object, .. } = spec else {
            return refuse("capability:scope_violation");
        };
        require(object.is_none() || *object == on, "capability:scope_violation")?;
        self.exercise(cap, amount, grants)?;
        Ok(Act { spec, holder: cap.object.ownership.principal().copied(), target: target.clone(), amount })
    }

    /// An output carries a capability only as the unchanged successor of a consumed one, as a root its
    /// grantor signs or, when that is a guarded object read or consumed here, its predicate judges (for
    /// minting and burning, in the defining transition of the resources), or as a narrower child of one its
    /// holder names here. A child's limits are its own: its uses count against its ancestors' too. Records
    /// every capability issued.
    pub fn check_outputs(&self, grants: &mut Grants) -> Rule<()> {
        for (out, object) in self.body.outputs.iter().zip(self.outputs) {
            let Some(c) = &out.capability else { continue };
            if let Identity::Successor { input } = out.identity {
                let p = self.inputs.get(input as usize).and_then(|o| o.capability.as_ref());
                require(p == Some(c), "capability:successor_mismatch")?;
            } else if c.lineage.is_empty() {
                let revoker = root_revoker(&c.spec, |id| Ok(self.definitions.new_one(id)))?;
                require(c.giver == revoker, "capability:malformed")?;
                require(self.signs(&revoker) || granting_object(out, self.guarded).is_some(), "capability:grantor_unsigned")?;
                grants.issue(&object.object_id, c, revoker);
            } else {
                let parent = Holder::of(self.inputs.iter().chain(self.refs).find(|o| Some(&o.object_id) == c.lineage.last()))?;
                let p = parent.capability;
                // What is left of its line lies with the one giver of them all
                require(c.giver == p.giver, "capability:not_attenuated")?;
                self.require_usable(parent, grants)?;
                let line = c.lineage.split_last() == Some((&parent.object.object_id, &p.lineage[..]));
                require(line && c.depth < p.depth && narrows(&c.spec, &p.spec) && within(c, p), "capability:not_attenuated")?;
                // A guarded object passes on under the principal of its accounts, and can revoke by it
                let revoker = parent.object.ownership.principal().copied();
                grants.issue(&object.object_id, c, revoker.unwrap_or_else(|| object_principal(&parent.object.object_id)));
            }
        }
        Ok(())
    }
}

/// Whether `child` permits nothing `parent` does not.
fn narrows(child: &CapabilitySpec, parent: &CapabilitySpec) -> bool {
    use CapabilitySpec::{Act, Burn, Mint, Spend};
    let subset = |a: &[Id], b: &[Id]| a.iter().all(|x| b.contains(x));
    match (child, parent) {
        (Act { scope, grantor, bound, object }, Act { scope: s, grantor: g, bound: b, object: o }) => {
            grantor == g && scope == s && (o.is_none() || object == o) && (b.is_none() || bound == b)
        }
        (Mint { resources }, Mint { resources: r }) | (Burn { resources }, Burn { resources: r }) => subset(resources, r),
        (Spend { grantor, resources, recipients }, Spend { grantor: g, resources: r, recipients: to }) => {
            let fewer = match (recipients, to) {
                (_, None) => true,
                (Some(mine), Some(to)) => subset(mine, to),
                (None, Some(_)) => false,
            };
            subset(resources, r) && grantor == g && fewer
        }
        _ => false,
    }
}
fn within(c: &Capability, p: &Capability) -> bool {
    let from = |a: Option<u64>, z: Option<u64>| z.is_none_or(|z| a.is_some_and(|a| a >= z));
    let until = |a: Option<u64>, z: Option<u64>| z.is_none_or(|z| a.is_some_and(|a| a <= z));
    let (c1, p1) = (&c.temporal, &p.temporal);
    from(c1.valid_from_ms, p1.valid_from_ms)
        && until(c1.expires_at_ms, p1.expires_at_ms)
        && until(c1.expires_at_cut_ms, p1.expires_at_cut_ms)
        && c.min_cut_ms >= p.min_cut_ms
}

/// Who may revoke a root capability: its grantor, or the one issuer of its resources, which must all be
/// defined and not of fixed supply.
pub fn root_revoker(s: &CapabilitySpec, definition: impl Fn(&Id) -> Rule<Option<Rc<Definition>>>) -> Rule<Id> {
    if let Some(grantor) = s.grantor() {
        return Ok(*grantor);
    }
    let mut issuer = None;
    for id in s.resources() {
        let d = definition(id)?.or_refuse("capability:not_issuable")?;
        require(d.supply_policy != SupplyPolicy::Fixed && *issuer.get_or_insert(d.issuer) == d.issuer, "capability:not_issuable")?;
    }
    issuer.or_refuse("capability:not_issuable")
}
