import ChronologLedger.Supply

/-!
# Capabilities: use, issue, delegation and revocation (`capabilities.ts`)

Every capability ever issued has a row in the ledger's `grants`, by whoever gave the first of its line, and object id: so
all of a line lie in one account's topic. A use reads the
capability and is charged to its row and to the row of every ancestor, so an ancestor's limits bound
everything under it. Revocations come first, then uses; all uses of a transition are summed per row
before the limits are checked.
-/

namespace ChronologLedger

/-- Replace the entry under a key. -/
def put {κ α : Type} [DecidableEq κ] (table : List (κ × α)) (key : κ) (value : α) : List (κ × α) :=
  (key, value) :: table.filter (·.1 ≠ key)

/-- The entry under a key. -/
def look {κ α : Type} [DecidableEq κ] (table : List (κ × α)) (key : κ) : Option α :=
  (table.find? (·.1 = key)).map Prod.snd

theorem look_put {κ α : Type} [DecidableEq κ] (t : List (κ × α)) (k : κ) (v : α) (j : κ) :
    look (put t k v) j = if k = j then some v else look t j := by
  by_cases h : k = j
  · simp [look, put, h]
  · have : (t.filter fun x => x.1 ≠ k).find? (fun x => x.1 = j) = t.find? fun x => x.1 = j := by
      rw [List.find?_filter]
      refine find_congr fun x _ => ?_
      by_cases hx : x.1 = j
      · simp [hx, Ne.symm h]
      · simp [hx]
    simp only [look, put, ite_eq_right h]
    rw [List.find?_cons_of_neg (by simpa using h), this]

/-- A capability by whoever gave the first of its line, and its id. -/
abbrev Granted := PrincipalId × ObjectId
abbrev Grants := List (Granted × GrantRecord)

/-- What a use of a capability was for: a target, or to make some of an asset by a take. -/
inductive Purpose where
  | act (target : PredicateTarget)
  | mint (takeIndex : Nat)
  deriving DecidableEq

/-- One use of a capability: what for, how much, and everything it is charged to. -/
structure Use where
  purpose : Purpose
  cap : ObjectId
  giver : PrincipalId
  lineage : List ObjectId
  amount : Nat

/-- The capability itself, then its ancestors from the root down. -/
def Use.charged (u : Use) : List Granted := (u.cap :: u.lineage).map (u.giver, ·)

/-- An exercised `ActCap`, as predicates see it. -/
structure Act where
  grantor : PrincipalId
  scope : String
  targetObjectId : Option Digest32
  boundDigest : Option Digest32
  holder : Option PrincipalId
  target : PredicateTarget
  amount : U256

/-- What a list of uses charges to one row. -/
def chargedTo (uses : List Use) (id : Granted) : Nat := (uses.map fun u => u.amount * u.charged.count id).sum

def maxNamed : Nat := 16

/-- The static shape of a proposed capability. -/
def checkCapabilityShape (c : Capability) : Result Unit := do
  let code := "capability:malformed"
  require (c.lineage.length ≤ 8 ∧ c.delegationDepth ≤ 8) code
  require ((∀ n ∈ c.limits.total, 0 < n.val) ∧ (∀ n ∈ c.limits.perTx, 0 < n.val) ∧
    ∀ p ∈ c.limits.period, 0 < p.lengthMs ∧ 0 < p.amount.val) code
  match c.spec with
  | .act _ scope _ _ => require (0 < scope.toUTF8.size ∧ scope.toUTF8.size ≤ 64) code
  | .mint ids => require (ids ≠ [] ∧ ids.length ≤ maxNamed ∧ sortedIds ids) code

/-- Everything stage 3 has read that a capability's use is judged against. -/
structure Loaded where
  inputs : List VersionedObject
  refs : List VersionedObject
  outputs : List VersionedObject

/-! ## Rows -/

def row (g : Grants) (id : Granted) : Result GrantRecord :=
  match look g id with
  | some x => .ok x
  | none => .error "capability:not_found"

/-- Whether the revoker of one of `ids` is among those who `may`; the first without a row is a fault. -/
def revocable (g : Grants) (may : PrincipalId → Bool) : List Granted → Result Bool
  | [] => .ok false
  | id :: ids => row g id >>= fun x => if may x.revoker = true then .ok true else revocable g may ids

def revoke (may : PrincipalId → Bool) (g : Grants) (r : Revocation) : Result Grants := do
  let x ← row g (r.giver, r.id)
  require (x.revoked = false) "capability:revoked"
  let may ← revocable g may ((r.id :: x.lineage).map (r.giver, ·))
  require (may = true) "capability:revoker_unsigned"
  .ok (put g (r.giver, r.id) { x with revoked := true })

/-- Neither the capability nor any ancestor is revoked. -/
def requireLive (g : Grants) (ids : List Granted) : Result Unit :=
  each (fun id => row g id >>= fun x => require (x.revoked = false) "capability:revoked") ids

/-- The period a time falls in, under a period limit. -/
def Limits.periodAt (l : Limits) (timeMs : Nat) : Nat := (l.period.map fun p => timeMs / p.lengthMs).getD 0

/-- Count one transition's charge to a row. `used` is counted only against a total, and
    `usedInPeriod` only against a period: a counter nothing bounds would let one use exhaust it. -/
def chargeRow (timeMs : Nat) (x : GrantRecord) (amount : Nat) : Result GrantRecord := do
  let used := if x.limits.total.isSome then x.used + amount else 0
  let now := x.limits.periodAt timeMs
  let inPeriod := if x.limits.period.isSome then (if now = x.period then x.usedInPeriod else 0) + amount else 0
  require (used < 2^256) "capability:quantitative_exceeded"
  require (x.period ≤ now) "capability:period_closed"
  require (inPeriod < 2^256) "capability:quantitative_exceeded"
  require ((∀ n ∈ x.limits.perTx, amount ≤ n.val) ∧ (∀ n ∈ x.limits.total, used ≤ n.val) ∧
    ∀ p ∈ x.limits.period, inPeriod ≤ p.amount.val) "capability:quantitative_exceeded"
  .ok { x with used, period := now, usedInPeriod := inPeriod }

/-- Charge every row the uses name, in the order first charged. -/
def settleUses (timeMs : Nat) (uses : List Use) (g : Grants) : Result Grants :=
  steps (fun g id => row g id >>= fun x => chargeRow timeMs x (chargedTo uses id) >>= fun y => .ok (put g id y))
    g (uses.flatMap Use.charged).eraseDups

/-! ## Use -/

/-- A capability in use: its object, and whether this transition consumes it. -/
structure Held where
  object : VersionedObject
  cap : Capability
  consumed : Bool

def holdCap (o : Option VersionedObject) (consumed : Bool) : Option Held :=
  o.bind fun o => o.capability.map (⟨o, ·, consumed⟩)

/-- The capability `p` picks among the inputs, then among the object references. -/
def findHeld (l : Loaded) (p : VersionedObject → Bool) : Result Held :=
  match (if (l.inputs.find? p).isSome then holdCap (l.inputs.find? p) true else holdCap (l.refs.find? p) false) with
  | some h => .ok h
  | none => .error "capability:not_found"
/-- The one a use names, which has to say truly who gave the first of its line. -/
def findCap (l : Loaded) (r : CapRef) : Result Held := do
  let h ← findHeld l fun o => o.ref = r.toObjectRef
  require (h.cap.giver = r.giver) "capability:not_found"
  .ok h

/-- Held by a signer who owns it, or by the predicate that guards it when the transition consumes it. -/
def Held.ByParty (b : IntentBody) (h : Held) : Prop :=
  match h.object.ownership with
  | .ownedByPrincipal p => p ∈ b.requiredSigners
  | .immutable => False
  | _ => h.consumed = true
instance (b : IntentBody) (h : Held) : Decidable (h.ByParty b) := by
  unfold Held.ByParty; split <;> infer_instance

def Held.holder (h : Held) : Option PrincipalId :=
  match h.object.ownership with
  | .ownedByPrincipal p => some p
  | _ => none
/-- The ids a use of it is charged to. -/
def Held.charged (h : Held) : List Granted := (h.object.ref.objectId :: h.cap.lineage).map (h.cap.giver, ·)

/-- Who passes it on, and can revoke what they passed on: its owner, or the object that holds it under the principal of its accounts. -/
def Held.party (h : Held) : PrincipalId :=
  match h.object.ownership with
  | .ownedByPrincipal p => p
  | _ => objectPrincipal h.object.ref.objectId

/-- Held, within its time and authority bounds, and not revoked, nor any ancestor of it. -/
def requireUsable (b : IntentBody) (timeMs : Nat) (g : Grants) (h : Held) : Result Unit := do
  let c := h.cap
  require (h.ByParty b) "capability:not_held"
  require ((∀ t ∈ c.validFromMs, t ≤ timeMs) ∧ (∀ t ∈ c.expiresAtMs, timeMs ≤ t) ∧
    (∀ t ∈ c.expiresAtAuthorityCutMs, b.authorityCutMs ≤ t)) "capability:expired"
  require (c.minAuthorityCutMs ≤ b.authorityCutMs) "capability:stale_authority"
  requireLive g h.charged

/-- Use `amount` of a capability. A use of nothing is refused. -/
def exercise (b : IntentBody) (timeMs : Nat) (g : Grants) (uses : List Use) (h : Held) (purpose : Purpose) (amount : Nat) :
    Result (List Use) := do
  requireUsable b timeMs g h
  require (0 < amount) "capability:zero_amount"
  let next := uses ++ [⟨purpose, h.object.ref.objectId, h.cap.giver, h.cap.lineage, amount⟩]
  require (∀ id ∈ h.charged, chargedTo next id < 2^256) "capability:quantitative_exceeded"
  .ok next

/-- A take that an asset says, which makes some of it. `free`: its issuer defines it here, or its program decides alone. -/
structure Need where
  take : Nat
  resourceId : ResourceId
  amount : Nat
  free : Bool

structure AuthState where
  needed : List Need
  uses : List Use
  acts : List Act

/-- The guarded object, read or consumed, that has accounts under `p`. -/
def owningObject (l : Loaded) (p : PrincipalId) : Option VersionedObject :=
  (l.inputs ++ l.refs).find? fun o => o.ownership.program.isSome && objectPrincipal o.ref.objectId = p
/-- Who may grant and revoke under `p`: a signer, or a guarded object, whose predicate then judges it (stage 5). -/
def speaks (signers : List PrincipalId) (l : Loaded) (p : PrincipalId) : Bool :=
  decide (p ∈ signers) || (owningObject l p).isSome
/-- Who grants a root power to act. -/
def CapabilitySpec.grantor : CapabilitySpec → Option PrincipalId
  | .act g _ _ _ => some g
  | .mint _ => none
/-- The object in whose name an output's capability is granted. -/
def grantingObject (l : Loaded) (o : ProposedObject) : Option VersionedObject :=
  match o.capability, o.identity with
  | some c, .fresh => if c.lineage = [] then c.spec.grantor.bind (owningObject l) else none
  | _, _ => none
/-- Who can revoke a capability: whoever granted or passed on it or an ancestor, nearest first. -/
def revokersOf (g : Grants) (r : Revocation) : List PrincipalId :=
  (r.id :: ((look g (r.giver, r.id)).map (·.lineage)).getD []).filterMap fun x => (look g (r.giver, x)).map (·.revoker)
/-- The object whose predicate answers for a revocation; none when a signer may revoke it. -/
def revokingObject (g : Grants) (signers : List PrincipalId) (l : Loaded) (r : Revocation) : Option VersionedObject :=
  if ∃ p ∈ revokersOf g r, p ∈ signers then none else (revokersOf g r).findSome? (owningObject l)
/-- The asset that says a take: only what is made of it. -/
def Go.byAsset (t : Go) : Option ResourceId :=
  t.mints.bind fun x => if t.by_ = assetPrincipal x.resourceId then some x.resourceId else none
/-- What has to be allowed for takes to make something. -/
def needsOf (b : IntentBody) (definition : ResourceId → Option ResourceDescriptor) (ts : List Go) : List Need :=
  ts.zipIdx.filterMap fun (t, i) => t.byAsset.map fun r => ⟨i, r, t.amount.val,
    decide (∃ d ∈ b.definitions, d.resourceId = r) || (definition r).any (·.supplyPolicy = .predicateControlled)⟩

def maxActs : Nat := 16

/-- The object a target names; `none` inside for a supply change, nothing at all when out of range. -/
def targetObject (l : Loaded) (ts : List Go) : PredicateTarget → Option (Option ObjectId)
  | .input i => l.inputs[i]?.map (some ·.ref.objectId)
  | .output i => l.outputs[i]?.map (some ·.ref.objectId)
  | .take i => ts[i]?.bind fun t => (owningObject l t.by_).map (some ·.ref.objectId)
  | .supply i => (ts[i]?.bind (·.supply)).map fun _ => none
  | .grant _ | .revocation _ => none

def useMint (b : IntentBody) (timeMs : Nat) (g : Grants) (s : AuthState) (h : Held) (i : Nat) : Result AuthState :=
  match s.needed.find? (·.take = i) with
  | none => .error "capability:unneeded_use"
  | some need => match h.cap.spec with
    | .mint ids => do
      require (need.resourceId ∈ ids) "capability:scope_violation"
      let uses ← exercise b timeMs g s.uses h (.mint i) need.amount
      .ok { s with uses, needed := s.needed.filter (·.take ≠ i) }
    | _ => .error "capability:scope_violation"

def useAct (b : IntentBody) (timeMs : Nat) (g : Grants) (l : Loaded) (ts : List Go) (s : AuthState) (h : Held) (target : PredicateTarget)
    (amount : U256) : Result AuthState := do
  require ((targetObject l ts target).isSome = true ∧ s.acts.length < maxActs) "intent:malformed_inputs"
  match h.cap.spec with
  | .act grantor scope named bound => do
    require (∀ t ∈ named, targetObject l ts target = some (some t)) "capability:scope_violation"
    let uses ← exercise b timeMs g s.uses h (.act target) amount.val
    .ok { s with uses, acts := s.acts ++ [⟨grantor, scope, named, bound, h.holder, target, amount⟩] }
  | _ => .error "capability:scope_violation"

def useCapability (b : IntentBody) (timeMs : Nat) (g : Grants) (l : Loaded) (ts : List Go) (s : AuthState) (u : CapabilityUse) :
    Result AuthState :=
  findCap l u.capRef >>= fun h => match u.use with
    | .act target amount => useAct b timeMs g l ts s h target amount
    | .mint i => useMint b timeMs g s h i

structure Authority where
  grants : Grants
  uses : List Use
  acts : List Act

/-- Whether somebody in whose name something is taken may say so. -/
def said (b : IntentBody) (l : Loaded) (t : Go) : Prop :=
  t.byAsset.isSome = true ∨ t.by_ ∈ b.requiredSigners ∨ (owningObject l t.by_).isSome = true
instance (b : IntentBody) (l : Loaded) (t : Go) : Decidable (said b l t) := by unfold said; infer_instance

/-- Stage 3: everybody in whose name something is taken said so. They sign, or are a guarded object that is read or consumed,
    whose predicate then judges the take (stage 5), or an asset, for what is made of it. That one speaks where its issuer
    defines it, where its program decides alone, or by a named use of a capability to mint; and its program is asked each time,
    if it has one. Every input is consumed by its owner's signature or its predicate. Revocations come before any use; a
    guarded object revokes as a signer does, and its predicate judges that too. -/
def authorize (b : IntentBody) (timeMs : Nat) (definition : ResourceId → Option ResourceDescriptor) (g : Grants) (l : Loaded) (ts : List Go) :
    Result Authority := do
  let live ← steps (revoke (speaks b.requiredSigners l)) g b.revocations
  require (∀ o ∈ l.inputs, ∀ p ∈ o.ownership.person, p ∈ b.requiredSigners) "auth:missing_owner_signature"
  require (∀ t ∈ ts, said b l t) "row:not_signed"
  let s ← steps (useCapability b timeMs live l ts) ⟨needsOf b definition ts, [], []⟩ b.capabilityUses
  require (∀ n ∈ s.needed, n.free = true) "supply:not_allowed"
  let charged ← settleUses timeMs s.uses live
  .ok ⟨charged, s.uses, s.acts⟩

/-! ## Issue and delegation -/

/-- `child` permits nothing `parent` does not. -/
def CapabilitySpec.Narrows : CapabilitySpec → CapabilitySpec → Prop
  | .mint c, .mint p => ∀ r ∈ c, r ∈ p
  | .act g s t b, .act g' s' t' b' => g = g' ∧ s = s' ∧ (∀ x ∈ t', t = some x) ∧ (∀ x ∈ b', b = some x)
  | _, _ => False
instance (c p : CapabilitySpec) : Decidable (c.Narrows p) := by
  unfold CapabilitySpec.Narrows; split <;> infer_instance

/-- The time and authority bounds of `c` lie within those of `p`. -/
def Capability.Within (c p : Capability) : Prop :=
  (∀ z ∈ p.validFromMs, ∃ a ∈ c.validFromMs, z ≤ a) ∧ (∀ z ∈ p.expiresAtMs, ∃ a ∈ c.expiresAtMs, a ≤ z) ∧
  (∀ z ∈ p.expiresAtAuthorityCutMs, ∃ a ∈ c.expiresAtAuthorityCutMs, a ≤ z) ∧ p.minAuthorityCutMs ≤ c.minAuthorityCutMs
instance (c p : Capability) : Decidable (c.Within p) := by unfold Capability.Within; infer_instance

/-- The one issuer of `ids`, all defined and none of fixed supply. -/
def issuerOf (definition : ResourceId → Option ResourceDescriptor) (ids : List ResourceId) : Result PrincipalId :=
  match ids.head?.bind definition with
  | none => .error "capability:not_issuable"
  | some first => require (∀ r ∈ ids, ∃ d ∈ definition r, d.supplyPolicy ≠ .fixed ∧ d.issuerPrincipalId = first.issuerPrincipalId)
      "capability:not_issuable" >>= fun _ => .ok first.issuerPrincipalId

/-- Who may issue, and later revoke, a root capability. -/
def rootRevoker (definition : ResourceId → Option ResourceDescriptor) : CapabilitySpec → Result PrincipalId
  | .act g _ _ _ => .ok g
  | .mint ids => issuerOf definition ids

/-- The row of a capability just issued. -/
def issued (c : Capability) (revoker : PrincipalId) : GrantRecord := { limits := c.limits, lineage := c.lineage, revoker }

/-- Stage 4's capability half, for one output and the object it becomes. -/
def checkCapabilityOutput (b : IntentBody) (timeMs : Nat) (l : Loaded) (g : Grants) (x : ProposedObject × VersionedObject) :
    Result Grants :=
  match x.1.capability with
  | none => .ok g
  | some c =>
    match x.1.identity with
    | .successor i =>
      require (∃ parent ∈ l.inputs[i]?, parent.capability = some c) "capability:successor_mismatch" >>= fun _ => .ok g
    | .fresh =>
      match c.lineage.getLast? with
      | none => do
        let revoker ← rootRevoker (fun r => b.definitions.find? (·.resourceId = r)) c.spec
        require (c.giver = revoker) "capability:malformed"
        require (revoker ∈ b.requiredSigners ∨ (grantingObject l x.1).isSome = true) "capability:grantor_unsigned"
        .ok (put g (c.giver, x.2.ref.objectId) (issued c revoker))
      | some last => do
        let h ← findHeld l fun o => o.ref.objectId = last
        -- What is left of a line lies with the one giver of all of it
        require (c.giver = h.cap.giver) "capability:not_attenuated"
        requireUsable b timeMs g h
        require (c.lineage = h.cap.lineage ++ [h.object.ref.objectId] ∧ c.delegationDepth < h.cap.delegationDepth ∧
          c.spec.Narrows h.cap.spec ∧ c.Within h.cap) "capability:not_attenuated"
        .ok (put g (c.giver, x.2.ref.objectId) (issued c h.party))

/-- Records every capability issued. -/
def checkCapabilityOutputs (b : IntentBody) (timeMs : Nat) (l : Loaded) (g : Grants) : Result Grants :=
  steps (checkCapabilityOutput b timeMs l) g (b.proposedOutputs.zip l.outputs)

end ChronologLedger
