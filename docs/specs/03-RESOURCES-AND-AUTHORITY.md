# 03 — Resources and Authority

**Status:** Active working draft, rewritten 2026-12-22 for a kernel that knows no module. No wire format is frozen ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)).  
**Central question:** *What constitutes ownership, exclusive consumption, conservation, bounded authority and economic forks?*  
**Sole owner of** (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)): `ResourceId`, `ResourceDescriptor`, `ResourceEntry`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `Capability`, `GrantRecord`, `StatementCore`, `SignedStatement`, the contents of the ledger's twelve tables (Spec 05 owns their layout), `IntentBody`, `TransitionIntent`, the consumption effect, the conservation checker and the six-stage kernel. Other specs import these. Code types: `packages/core/src/transition.ts`.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

---

## 1. Resource-Oriented Hybrid Object Model (Path B Core)

### 1.1 Why Versioned Capability Objects Fit Chronolog Better Than Account-Nonce Ledgers

Global account-nonce ledgers assume a single total transaction order over a shared mutable balance map. That assumption conflicts directly with Chronolog's core strengths: local-first offline authoring, per-domain topics and state, replayable authenticated input cuts, and per-domain finality ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).

A **hybrid versioned capability-object / extended-UTXO model** aligns natively with Chronolog:

| Property | Global Account-Nonce Ledger | Pure UTXO | Hybrid Versioned Capability Objects (Path B) |
| :--- | :--- | :--- | :--- |
| **Linearity & conservation** | Runtime balance-map invariant across global state | Structural (single-use outputs) | **Structural AND kernel-enforced** across both linear UTXOs and versioned objects |
| **Offline preparation** | Fragile (account nonces serialize unrelated intents) | Natural (spend disjoint UTXOs) | **Natural** (disjoint owned objects prepare offline in parallel) |
| **Transaction dependencies** | Implicit (discovered only during sequential execution) | Explicit input references | **Explicit** (`consumedInputs` + `readOnlyRefs` form a static dependency graph) |
| **Stateless witnesses** | Requires opening large global account & nonce tables | Compact per-UTXO proofs | **The tables-tree nodes the transition reads**, and single-entry prolly proofs (§1.3, Spec `05`) |
| **Execution order** | Forces total global order on unrelated transfers | Contention on shared state | **Both `owned` and `shared` objects execute in the domain's authored order and count once in its final prefix** (§3) |
| **Formal verification** | Must reason over global mutable state & reentrancy | Clean local predicates | **State-derived pure predicates + kernel-enforced conservation & payout allocation**, zero mutable call trees |
| **Chronolog integration** | Requires a synthetic global `$assets` partition across domains | Signed consumption facts | **Signed transitions folded by a pinned page-log reducer on the domain's `ledger` topic** (§1.3) |

**Domain Ownership Invariant:** Every resource object belongs to exactly one ledger binding `(logId, domainId)`: the page log's id and the domain whose `ledger` topic holds it. The kernel refuses an intent naming another log or domain (`intent:wrong_domain`). There is no ambient global `$assets` table cutting across domains. Value moves between ledgers through imports: one acts on a row of another that is shown to it ([Spec 06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

---

### 1.2 Encoding, Principals & Resources

All ledger structures use **Strict Ledger CBOR** (`encodeLedgerCbor` / `decodeLedgerCbor`, [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)) and the hash preimage registry ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

* **Deterministic CBOR (RFC 8949):** definite lengths, shortest integers, unique sorted map keys, a round-trip equality check on decode, depth at most 32, no floats.
* **Quantities are `U256`**, encoded as `bstr(32)`, unsigned big-endian, without stripping zeros. Every `U64` is an exact `bigint`.
* **Identifiers** (`PrincipalId`, `ObjectId`, `ResourceId`, `txId`, digests) are `bstr(32)`. ML-DSA-65 keys are `bstr(1952)`, signatures `bstr(3309)`. A `CasRef` is `['cas', bstr(32)]`, written `cas:sha256-<64 hex>` in JSON.
* `encodeUtf8LenPrefixed(s) = uint32be(utf8ByteLen(s)) || utf8(s)`.
* **Nothing unknown is ignored.** A decoder refuses a missing, extra or malformed field; the kernel never drops or shortens a field that carries value or authority.

Types and codecs are in `packages/core/src/transition.ts`. No ledger is deployed, so formats change without migration until the wire freeze of [Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md).

#### Principals and the ledger's authority
```text
principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes[1952])   // bstr(32)
```
A transition fact carries the ML-DSA-65 key of each signer (`TransitionPayload.keys`). A principal id is the hash of its key, so the key proves itself and needs no directory.

The ledger's authority is the binding's signed config (`LedgerProgramConfig`, `packages/ledger-program/src/reducer.ts`): `authorityCutMs`, which intents must name; `revokedPrincipals`; the names of the roles predicates may ask about (`roles`); `maxFuel`; and whether transitions may add programs (`programs: 'open' | 'genesis'`, §1.3). Changing it is a rebind, a Chronolog authority act. Who has a role is not in the config. The reducer asks Chronolog's authority at the fact (`ctx.can`) for each principal that signs the transition or a statement it names, and gives predicates those pairs as `ctx.caps`, ordered by principal and role. Someone else's role is not visible: `CtxHasCap` is false for a principal that signed nothing. The kernel refuses a transition that lacks a signer's key, so its author cannot hide a role. More than 256 pairs are refused.

The kit's `office` module builds on this: a treasury whose members are whoever has a role when the transition is made. Whoever can grant that role on the log decides about what the office holds. TODO(upstream): read revoked principals from the authority domain too.

#### Resources
```text
ResourceId = SHA-256("chronolog-ledger/resource/v1" || originLogId[32] || encodeUtf8LenPrefixed(originDomainId)
                     || issuerPrincipalId[32] || salt[32])                    // bstr(32)
```
```ts
interface ResourceDescriptor {
  resourceId: Bytes32
  kind: 'fungible' | 'non-fungible'
  originLogId: Bytes32
  originDomainId: string
  issuerPrincipalId: Bytes32
  salt: Bytes32
  displayDecimals: number            // display only; 0 for a non-fungible resource
  supplyPolicy: 'fixed' | 'capability-controlled' | 'capped' | 'predicate-controlled'   // the last: policyPredicateRef decides every mint and burn; no capability is needed, but one that is named must allow it
  maxSupply: U256 | null             // set exactly when 'capped'; bounds what circulates
  policyPredicateRef: CasRef | null  // a predicate that judges every mint and burn
  metadataDigest: Bytes32
}
type ResourceEntry =
  | { resourceId: Bytes32; amount: U256 }       // fungible, > 0
  | { resourceId: Bytes32; units: Bytes32[] }   // non-fungible: 1 to 16 ids, sorted, unique
```

A resource is defined in the genesis or by a transition (`IntentBody.definitions`). A transition's definition must name this log and domain, match its preimage (`resource:invalid_descriptor`), be signed by the issuer (`resource:issuer_unsigned`), be new (`resource:already_defined`), and use a policy predicate the ledger has (`predicate:unknown_program`).

* **First supply.** The defining transition may mint without a capability, since the issuer signs it. It is also the only transition that can create a `MintCap` or `BurnCap` for the resource (§1.5).
* **`fixed`:** only the defining transition mints, nothing burns, and no such capability exists (`conservation:supply_fixed`, `capability:not_issuable`).
* **Units** are 32-byte ids the minter chooses. The table `units` records every unit ever minted, so one that was burned can never be minted again (`conservation:unit_already_minted`).

#### Objects
A live object is addressed by `ObjectRef = { objectId, version }`:

1. **Fresh** output `j`: `objectId = SHA-256("chronolog-ledger/obj/v1" || txId[32] || uint32be(j))`, version `0`.
2. **Successor** of input `i`: the input's `objectId`, version plus one (`object:version_overflow` at 2^64 − 1). At most one output succeeds an input (`intent:malformed_inputs`).

A fresh output whose id is live is refused, or for a capability one that ever was (`object:already_exists`); an `immutable` output must be fresh (`object:invalid_version`). **No `(objectId, version)` is ever consumed twice in a domain's history.**

> **Decided, not built yet.** It is built together with the size of a step (Spec 07 §7.2), and saves a row of every new object there. Until then the kernels look into `consumed` too, and a genesis may choose its ids.
>
> * **A genesis counts as a transaction.** `genesisId = SHA-256("chronolog-ledger/genesis/v1" || logId[32] || encodeUtf8LenPrefixed(domainId))`, its object `i` has the id `freshObjectId(genesisId, i)`, and `createdTxId` is `genesisId`. The ids of a genesis with `n` objects are exactly those for 0 to `n − 1`, in any order (`object:invalid_genesis`). The domain is in it because one log can hold several ledgers, whose objects, and the accounts of guarded ones, would otherwise share ids. So one rule gives every id.
> * **A fresh output is refused if its id is live.** Its row in `objects` is written anyway, so this costs nothing. `consumed` is not looked into. A payment into an account makes no object and looks into neither.
> * **A new capability is refused if `grants` has a row under its id** (`object:already_exists`). That row is written anyway too.
> * **Why that is enough.** Every id is the hash of a transaction, or of the genesis, and a place in it. If no two different strings hashed in the ledger's history have the same SHA-256, an id can only come back with the same transaction, which its receipt refuses. That no version is consumed twice does not rest on this: what is consumed is always looked up in `consumed`.

---

### 1.3 Ledger State on a Page Log: Tables, Programs & Effects

The ledger is one pinned program on a Chronolog page log: the bundled kernel, bound to the ledger domain's `ledger` topic. Chronolog orders facts, authenticates authors, folds, decides finality and checkpoints. The topic's JSON, `LedgerStateJson` (`packages/ledger-program/src/state.ts`; Spec `05` §2.1 owns its storage), names the format `chronolog-ledger-state/v3`, the tables root, and the genesis entries not yet in the tree (`pending`).

**The twelve tables** share one Chronolog prolly tree. Spec `05` §2.2 owns the tree's layout; this spec owns what each table holds:

| Table | Key | Value |
| :--- | :--- | :--- |
| `objects` | `objectId` | the live `VersionedObject` |
| `accounts` | `principalId \|\| resourceId` | `AccountRecord { balance }`, above zero (below) |
| `consumed` | `[objectId, version]` | `ConsumedMarker { txId, factId, authorTimeMs, object }`; `object` is the hash of what it said, by which the ledger can still tell later (Spec 07 §4) |
| `definitions` | `resourceId` | `ResourceDescriptor` |
| `supply` | `resourceId` | `SupplyRecord { resourceId, totalMinted, totalBurned, circulating }` |
| `units` | `resourceId \|\| unit` | `UnitMarker { mintTxId }` |
| `grants` | capability `objectId` | `GrantRecord` (§1.5) |
| `programs` | program digest | the canonical CRL program |
| `imports` | `actor \|\| importId` | `ImportMarker { txId, atMs, sourceLogId, sourceDomainId }`: something of another ledger, used up by who acted on it (Spec 06 §1.4) |
| `requests` | `requestKey` (§2.1) | `{ txId, outcomeDigest }` |
| `receipts` | `planId` (§2.1) | `{ txId, outcomeDigest }` |
| `intentions` | effect id | `{ id, topic, payload }` |

The genesis (`genesisState`) fills them under the same rules as a transition: objects at version 0, value counted into supply, capabilities as roots, only programs it holds (`object:invalid_genesis` otherwise). After that only `objects` and `accounts` ever lose an entry. A receipt is what keeps a transaction, and with it the ids it makes (§1.2), from coming back. So whoever adds a way to remove receipts may remove one only when its transaction can never be accepted again. The ledger counts no heights: a transition's position is its fact's place in authored order, `(authorTimeMs, factId)`, and the time the kernel compares with every bound is the fact's author time (`effectiveTimeMs`).

**Accounts.** An account is what one principal, or one object guarded by a predicate, has of one fungible resource outside objects. There is nothing to open: it exists while it holds something. Objects and accounts are two places for the same value, under one conservation check (§2.3).

* **Out:** the intent lists `withdrawals`, at most one for each account. The owner signs, or is an object read or consumed here whose predicate accepts the withdrawal, or a `withdraw` use of a `SpendCap` covers it and is charged exactly the amount (§1.5). The balance from before the transition must cover it (`account:insufficient`), so nothing can be spent that the same transition pays in.
* **In:** an output with identity `account` adds its amounts to its owner's accounts and leaves no object. It is otherwise an output like any other: conserved, allocated, bound by a `SpendCap`'s recipients. Predicates see it as a fresh output owned by a principal, so a module written for objects pays into accounts unchanged.
* **No conflicts:** a withdrawal names no version. Two payments signed at the same time from one account both apply if the balance covers both.
* **Reading:** the keys of one principal are one range of the tree, and one path proves one balance.

**Accounts of objects.** An object's accounts are those of the principal `objectPrincipal(objectId)`, a hash no key has (Spec 00 §2.2).

* **In:** anyone pays in as into any account. The object is not touched, so payments neither conflict with each other nor void an approval that names the object's version.
* **Out:** a withdrawal needs the object, guarded by a predicate, among the references or the consumed inputs, and nothing else: no signature, no capability. The predicate runs once for each withdrawal, with the target `withdrawal` and a redeemer of its own, and sees every account the transition touches (`CtxAccounts`, Spec 04 §2.4). Taking value out is thus a permission apart from consuming the object: a module written without accounts in mind refuses the target and keeps what is paid in.
* **At the same time:** when the object is only read, its version stays, so payouts from one object do not conflict with each other. Its predicate judges each by the balance before that transition. It cannot count what earlier ones took unless it records that in the object, which means consuming it.
* **Going on:** a successor keeps the object's id and so its accounts. What is left when an object ends without a successor, and what is paid in afterwards, nobody can take out again.
* An object owned by a principal has no accounts of its own. An object sent to an `objectPrincipal` is lost, for nobody signs for it.

**One commitment.** The 32 bytes of the tables root (`ledgerStateRoot`) are the `domainStateRoot` wherever a ledger state is named. Chronolog's checkpoint commits to the topic JSON, the JSON to the tables root, and the root to every entry. The kernel uses the tables through one interface with two backings, the `chronolog:prolly` builtin in the reducer and Chronolog's prolly in Node, which give identical roots.

**Programs.** A predicate is a content-addressed CRL program. The ledger runs only programs in its `programs` table: those of the genesis and, when the binding says `open` (what `LedgerSession.config` gives unless told otherwise), those a transition adds (`IntentBody.programs`; otherwise `predicate:programs_closed`). An output guarded by a program the ledger lacks is refused (`predicate:unknown_program`), because nobody could ever spend it. The owners of a log thereby choose exactly which modules it runs.

**Witnesses** (`chronolog-ledger-witness/v4`) hold the tree nodes a transition reads, its programs among them. Spec `05` owns them.

#### Effects
Every consumption of an object guarded by a predicate writes one effect intention, and nothing else does. Its topic is `ledger.consumed`, its slot `<objectId hex>:<version>` (`consumptionSlot`), and its payload

```text
{ txId, objectId, version, predicate, datum, redeemer,
  outputs: [{ objectId, version, owner, resources: [{ resourceId, quantity, units }] }] }   // the outputs allocated to it (§2.4);
                                                       // objectId and version are empty for a payment into an account
```

The kernel writes it from the accepted transition, so it is true whatever the predicate says about itself. A module's kit decodes it into its own terms, such as "released to the seller".

Chronolog derives the effect id from the request and the slot, so a retry names the same effect. `LedgerSession.submit` puts a `release` for each new intention into the same fact; the closed `chronolog/effects` program refuses a release whose intention or digest does not match, and with it the whole fact. Chronolog hands a release out once it is final. Local delivery never affects the ledger.

---

### 1.4 `OwnershipGuard` & `VersionedObject`

Every object has exactly one guard:

```ts
type OwnershipGuard =
  | { kind: 'immutable' }
  | { kind: 'ownedByPrincipal'; principalId: Bytes32 }
  | { kind: 'ownedByPredicate'; predicateRef: CasRef; paramsDigest: Bytes32; checkOnInit: boolean }
  | { kind: 'sharedByPredicate'; domainId: string; predicateRef: CasRef; paramsDigest: Bytes32 }

interface VersionedObject {
  objectId: Bytes32
  version: U64
  domainId: string
  ownership: OwnershipGuard
  resources: ResourceEntry[]          // sorted by resourceId, unique, at most 16
  datum: Uint8Array                   // Strict Ledger CBOR, at most 4096 bytes
  capability: Capability | null       // §1.5; an object with one holds no resources
  provenance: { originLogId: Bytes32; originDomainId: string; createdTxId: Bytes32 }
}
```

1. **`immutable`**: read by reference, never consumed (`object:immutable_consumed`).
2. **`ownedByPrincipal`**: consumed with the owner's signature, or, for an object that holds resources and no capability, with one named `spend` use of a `SpendCap` for each resource (§1.5). It has no predicate, so whoever is paid this way can spend the payment with their signature alone.
3. **`ownedByPredicate`**: consumed when the predicate accepts. With `checkOnInit`, the predicate also judges its creation.
4. **`sharedByPredicate`**: the predicate judges both creation and consumption. `domainId` must be the intent's (`intent:wrong_domain`).

| Transition | Requires |
| :--- | :--- |
| `ownedByPrincipal` → any | the owner's signature or `SpendCap` uses, and the new guard's predicate where it judges creation |
| `ownedByPredicate` / `sharedByPredicate` → any | the consumed guard's predicate, and the new guard's where it judges creation |
| `immutable` → any | never |

---

### 1.5 Capabilities

Authority is explicit, bounded and carried by an object; no address has ambient permission.

```ts
type CapabilitySpec =
  | { kind: 'MintCap' | 'BurnCap'; resourceIds: Bytes32[] }
  | { kind: 'SpendCap'; grantor: Bytes32; resourceIds: Bytes32[]; allowedRecipients: Bytes32[] | null }
  | { kind: 'ActCap'; grantor: Bytes32; scope: string; targetObjectId: Bytes32 | null; boundDigest: Bytes32 | null }

interface Capability {
  spec: CapabilitySpec
  limits: { total: U256 | null; perTx: U256 | null; period: { lengthMs: U64; amount: U256 } | null }
  temporalBound: { validFromMs: U64 | null; expiresAtMs: U64 | null; expiresAtAuthorityCutMs: U64 | null }   // inclusive
  minAuthorityCutMs: U64
  delegationDepth: number             // levels that may still be delegated below it, at most 8
  lineage: Bytes32[]                  // its ancestors' ids, the root first, the parent last
}
interface GrantRecord {               // table `grants`, by the capability's object id
  limits; lineage; revoker: Bytes32; revoked: boolean
  used: U256; period: U64; usedInPeriod: U256
}
```

* A **`SpendCap`** lets its holder spend what the grantor owns. With `allowedRecipients`, every output that carries the resource must belong to one of them or to the grantor, and the transition may not mint or burn it.
* An **`ActCap`** lets its holder act for the grantor within `scope`. The kernel knows no scope: it checks the use and shows it to the predicates, which decide what it is worth.

**Identity.** A capability is identified by its object id, which a successor keeps. The object says who holds it; its grant record, written at issue and never removed, says what is left of it. A use only reads the object, so two uses signed at the same time do not conflict.

**Use.** Each use is named, in `capabilityUses` or as a delta's `authorizingCapRef`; the kernel never searches for a capability. Each is checked in this order:

1. The object is an input or a read-only reference of the transition and carries a capability (`capability:not_found`).
2. The capability covers the use: grantor, resource and recipients, or target and kind (`capability:scope_violation`). A `spend` or `withdraw` use for something that needs none, such as a withdrawal from the account of an object consumed here, is refused (`capability:unneeded_use`).
3. It is held: its owner signs, or it is guarded by a predicate and consumed here, so that the predicate decides (`capability:not_held`).
4. Its time bounds and authority cut hold (`capability:expired`, `capability:stale_authority`).
5. Neither it nor an ancestor is revoked (`capability:revoked`).
6. The amount is above zero (`capability:zero_amount`).

A unit counts as 1. A `spend` use counts all the input holds of the resource, change that returns to the grantor included; a `withdraw` use counts exactly the withdrawal. A limit per period or transaction therefore belongs on an account. An input or withdrawal whose owner does not sign, nor is an object consumed here (§1.3), and which is not covered in full is refused (`auth:missing_owner_signature`).

**Limits.** The uses of a transition are summed per record before any limit is checked, so splitting a use evades nothing. Each counts against the capability **and every ancestor**: an ancestor's limits bound everything below it, whatever its children say. With `n` the sum for a record, `n ≤ perTx`, `used + n ≤ total` and `usedInPeriod + n ≤ period.amount` must hold (`capability:quantitative_exceeded`). `used` counts only against a `total`, and `usedInPeriod` only against a `period`, so nobody can fill a counter that bounds nothing.

**Periods.** A transition's period is `effectiveTimeMs / lengthMs`, rounded down. A later period than the record's starts a new count; an earlier one is refused (`capability:period_closed`). A spent period therefore cannot be reopened by dating a fact earlier. Dating one ahead spends the next period's amount and closes the current period. Within the finality window around a boundary, a spender may choose between the two periods.

**Issue.** An output carries a capability only as one of these:

* **A successor** of the input that carries it, unchanged (`capability:successor_mismatch`). This is how a capability changes hands.
* **A root**, with an empty `lineage`: a `SpendCap` or `ActCap` when its grantor signs or, if that is the principal of a guarded object's accounts, when the transition reads or consumes the object and its predicate accepts the grant (§2.2); a `MintCap` or `BurnCap` in the transition that defines all its resources, which share one issuer and are not `fixed` (`capability:grantor_unsigned`, `capability:not_issuable`). The genesis may hold roots too.
* **A child** of a capability its holder names here and could use now, with `delegationDepth` smaller than the parent's (`capability:not_attenuated`). Its resources, recipients, target, digest and time bounds are no wider, and its `lineage` is the parent's followed by the parent's id. It may state any limits, since its uses count against the parent's too.

**Revocation.** `IntentBody.revocations` lists capability ids. A signer must be the `revoker` of the id or of one of its ancestors (`capability:revoker_unsigned`): the grantor, the issuer, or the holder who delegated it. A guarded object, as grantor or as holder of the parent, has the principal of its accounts there: it revokes when the transition reads or consumes it and its predicate accepts the revocation. It takes effect before any use in the same transition, is permanent, and covers everything below the id.

---

## 2. The Transition

### 2.1 Non-Circular `IntentBody` → `txId` → Outputs

An output's id depends on `txId`, so what is signed names outputs by position and never by id:

```text
txId       = SHA-256("chronolog-ledger/tx/v2" || encodeLedgerCbor(IntentBody))
sigPayload = SHA-256("chronolog-ledger/tx-sig/v1" || logId[32] || encodeUtf8LenPrefixed(domainId) || txId[32])
```

`planId` names the same transition without who signs it and what statements it relies on:

```text
planId     = SHA-256("chronolog-ledger/plan/v1" || encodeLedgerCbor(IntentBody with requiredSigners = [] and no statement references))
```

A statement cannot name the `txId` of a transition that relies on it, since the body names the statement. It can name the `planId`, which predicates see (`CtxPlanId`). People can thus agree to one exact transition, whatever it does, each on their own device and before it is known who else will. The kit's `treasury` counts such approvals like signatures.

Each required signer signs the 32 bytes of `sigPayload`. The signers are part of the body, so nobody can change the set a predicate sees.

```ts
type ReadOnlyRef =
  | { kind: 'object'; objectRef: ObjectRef }
  | { kind: 'import'; importId: Bytes32; target: PredicateTarget } // Spec 06 §1.4
  | { kind: 'statement'; digest: Bytes32 }                        // below

type PredicateTarget = { kind: 'input' | 'output' | 'resourceDelta' | 'withdrawal' | 'grant' | 'revocation'; index: number }

interface ProposedObject {
  identity: { kind: 'fresh' } | { kind: 'successor'; inputIndex: number } | { kind: 'account' }   // §1.3
  ownership: OwnershipGuard
  resources: ResourceEntry[]
  datum: Uint8Array
  capability: Capability | null
  allocatedTo: number | null          // the predicate-guarded input this output settles (§2.4)
}
interface CapabilityUse {
  capRef: ObjectRef
  use: { kind: 'spend'; inputIndex: number; resourceId: Bytes32 }
     | { kind: 'withdraw'; withdrawalIndex: number }
     | { kind: 'act'; target: PredicateTarget; amount: U256 }
}
interface Withdrawal { principalId: Bytes32; resourceId: Bytes32; amount: U256 }
// Rows (Spec 17 §2). Days are whole days of the time that counts, in UTC
type RowSource = { kind: 'balance'; owner: Bytes32; resourceId: Bytes32 } | { kind: 'row'; rowId: Bytes32 }
type Named = { kind: 'one'; principalId: Bytes32 } | { kind: 'layer' }     // whoever lays the row
interface RowTerms {
  by: Named | null                    // who may let it go, besides the owner. null: anybody
  of: Bytes32; least: U256; per: U256 | null   // at least `least` of `of` for each begun `per`, never 0. null: the whole row is one piece
  only: Named | null
  from: U64; until: { kind: 'day'; number: U64 } | { kind: 'days'; number: U64 }   // days: 1 to 36,525, from when it is laid
  bound: boolean
}
interface Laying { terms: RowTerms; form: RowTerms | null }   // form: how the owner takes what they are paid. null: free
interface RowTake { by: Bytes32; row: number; to: Bytes32; amount: U256; laid: Laying | null }   // row: its place in `rows`
interface RowWant { to: Bytes32; of: Bytes32; amount: U256; form: RowTerms | null }
interface ResourceDelta {
  entry: ResourceEntry
  direction: 'mint' | 'burn'
  authorizingCapRef: ObjectRef | null // null only for a mint of a resource defined here
}
interface IntentBody {
  logId: Bytes32
  domainId: string
  authorityCutMs: U64
  requiredSigners: Bytes32[]          // sorted, unique
  consumedInputs: ObjectRef[]         // sorted by objectId, unique
  withdrawals: Withdrawal[]           // sorted by principal, then resource, unique
  rows: RowSource[]                   // what the takes take from, unique
  takes: RowTake[]
  wants: RowWant[]                    // what somebody has to get from others, beside what their rows say
  readOnlyRefs: ReadOnlyRef[]
  capabilityUses: CapabilityUse[]
  revocations: Bytes32[]              // sorted, unique
  programs: Uint8Array[]
  definitions: ResourceDescriptor[]
  proposedOutputs: ProposedObject[]
  resourceDeltas: ResourceDelta[]
  redeemersByTarget: { target: PredicateTarget; redeemer: Uint8Array; fuelLimit: U64 }[]
  declaredBounds: { maxFuel: U64; maxOutputs: number; maxDatumBytes: number; validFromMs: U64 | null; validUntilMs: U64 | null }
  commandId: Bytes32 | null
}
interface TransitionIntent { body: IntentBody; signatures: (Uint8Array | null)[] }   // one place per required signer, in order
```

**One signature where one is enough.** The entry's id covers the log, the domain, the author, the date and the whole transaction, and the author signs it. So if the author is one of `requiredSigners`, that signature counts for the body too: their place in `signatures` is `null`, and has to be (`auth:signed_twice`), so there is one way to write it. In any other place `null` is refused (`auth:not_signed`). Their key comes with the entry and not in `keys`, also for a statement of theirs. Whoever signs beside them signs the body. So does whoever lets somebody else enter it, and the one who enters it then need not be a signer.

- The kernel takes who the author is from the host, as it takes every verdict on a signature (Spec 11 §2). In a private domain that is the author inside the envelope.
- **To enter a transaction that names one as a signer is to agree to it.** So whatever enters entries for a person shows them this one before, as `Wallet.send` does, and puts in nothing but what was shown.
- **In a ledger whose steps others check, nobody's signature on an entry counts yet**, and everybody signs the body. A step's input does not show who signed its entry, so such a step could not be proved elsewhere (Spec 07 §4).

| Per transition | At most | Per transition | At most |
| :--- | ---: | :--- | ---: |
| inputs, withdrawals, references, outputs | 32 each | acts (`ActCap` uses) | 16 |
| signers, deltas, statements | 16 each | imports, definitions | 8 each |
| capability uses, revocations | 32 each | programs | 4 |
| accounts withdrawn from or paid into | 64 | rows, takes | 32 each |
| wants | 16 | | |

**Output references.** A datum map `{ kind: 'outputOrdinal', index }` names another output of the same intent. After `txId` it becomes `{ kind: 'existing', objectRef }` (`materializeOutputs`); any other shape, an index out of range, or an output paid into an account is refused (`intent:malformed_inputs`).

#### Signed statements
A statement is something principals signed outside the transaction: an agreement, a vote, a quote.

```ts
interface StatementCore { logId: Bytes32; domainId: string; authorityCutMs: U64; typeId: Bytes32; signers: Bytes32[]; payload: Uint8Array }
interface SignedStatement { core: StatementCore; signatures: Uint8Array[] }
```
```text
typeId = SHA-256("chronolog-ledger/statement-type/v1" || encodeUtf8LenPrefixed(name))
digest = SHA-256("chronolog-ledger/statement/v1" || encodeLedgerCbor(StatementCore))      // signed by every signer
```

The fact carries statements and the intent names each by digest, so the transaction's signers commit to them. The kernel verifies log, domain, authority cut and every signature. What a type means is its module's business. A statement is not consumed: a module that must count one only once has to bind it to an object.

One type needs no signer, and may have none: a **finding** (`chronolog-ledger/finding/v1`), which the ledger establishes itself on evidence the fact carries beside it (Spec 07 §3).

#### Replay and retries
* **A plan is accepted once.** Stage 1 refuses a `planId` the table `receipts` holds (`intent:duplicate_already_committed`), so a mint, a revocation or a payment under an allowance cannot be replayed although it may consume nothing. The plan leaves out who signs the transition and which statements it relies on. So what members approved in statements happens once, whichever of them carries it out and with whichever approvals; were receipts kept per `txId`, a second member could pay the same bill again from a treasury that is only read.
* **`commandId`** makes two otherwise equal plans distinct, and one request unique: `requestKey = SHA-256("chronolog-ledger/request/v1" || logId || encodeUtf8LenPrefixed(domainId) || encodeLedgerCbor(requiredSigners) || commandId)`. A different transition under the same key is refused (`intent:command_id_conflict`), so a client that retries with other change outputs cannot pay twice.
* A transition needs at least one signer or input (`intent:malformed_inputs`).

---

### 2.2 Required Predicates & the Six Stages

#### Callers never choose predicates
The kernel derives the list from state, outputs and definitions alone, in this order:

1. **Inputs** guarded by a predicate.
2. **Outputs** guarded by `sharedByPredicate`, or by `ownedByPredicate` with `checkOnInit`.
3. **Resource deltas** whose resource has a `policyPredicateRef`.
4. **Withdrawals** from an account of an object. The predicate is the object's, and so is the datum.
5. **Grants**: fresh outputs with a root `SpendCap` or `ActCap` whose grantor is the principal of an object's accounts. The index is the output's.
6. **Revocations** that no signer may make, by the nearest object in the line that may. The index is that in `revocations`.

The last three are done in the name of a guarded object the transition reads or consumes. Its predicate is asked about each on its own, whatever else the transition does with the object: whoever may close a vault, or take what a contract owes them, cannot add an allowance over the rest. A predicate that does not know a target refuses it, as every kit module does. The view shows that an output carries a capability, not which; a module that grants should ask people who agree to the whole transition (`signedBy`, or a statement over the plan).

`redeemersByTarget` must match that list position by position.

#### The six stages
`executeTransition(state, intent, ctx)` (`packages/ledger-program/src/kernel.ts`) is the single execution specification. The first check that fails decides the code; the reducer reports it with its stage, and the state stays as it was. The kernel knows no module.

```text
Stage 0  Bytes
  0a  they cost no more than the binding's maxFuel, before anything is
      decoded (below)                                                  bounds:exceeded
  0b  the intent, the statements, the imports and the evidence decode  codec:invalid_cbor
Stage 1  Syntax
  1a  the body re-encodes and decodes exactly                          codec:invalid_cbor
  1b  logId and domainId are this ledger's                             intent:wrong_domain
  1c  validFromMs <= effectiveTimeMs <= validUntilMs                   bounds:invalid_window
  1d  counts, datum sizes, Σ fuelLimit <= maxFuel <= the binding's,
      and count + Σ fuelLimit <= the binding's (below)                 bounds:exceeded
  1e  a signer or an input; signers, inputs, revocations sorted and
      unique; one signature per signer; no statement or import twice  intent:malformed_inputs
  1f  withdrawals sorted, unique, above zero; a payment into an
      account has a principal, amounts, no datum, no capability         account:malformed
      rows unique; takes and wants above zero and below 2^128, each
      take from a row that is named                                    row:malformed
  1g  each output: shared domain, capability shape, a capability
      carries no value       intent:wrong_domain | capability:malformed | capability:carries_value
  1h  outputs materialize           intent:malformed_inputs | object:version_overflow | bounds:exceeded
  1i  replay              intent:duplicate_already_committed | intent:command_id_conflict
Stage 2  Signatures
  2a  authorityCutMs equals the binding's                              auth:authority_cut_mismatch
  2b  each signer signed the body, or else the entry, and never both;
      their key hashes to them and is not revoked                      auth:not_signed | auth:signed_twice |
                                                                       auth:unknown_principal | auth:revoked | auth:invalid_signature
  2c  each named statement, in order: digest, log and domain, an
      authority cut not above the intent's, shape, then 2b per signer  statement:mismatch | statement:wrong_domain |
                                                                       statement:future_authority | statement:malformed
Stage 3  Reads and authority
  3a  inputs are unconsumed and live at their version                  object:already_consumed | object:not_found
  3b  references are live, not also inputs, not repeated               intent:malformed_inputs | object:not_found
      each named import, in order: the one carried, its state
      certified, its row in that state                                 import:mismatch | qc:* | import:not_in_state
      no import carried that is not named                              import:mismatch
      each row that was laid is there                                  row:absent
      at most 64 accounts                                              bounds:exceeded
      each named import, in order: a predicate acts on it, for whom
      it is not used up                                                import:bad_target | import:already_used
      in a re-run for a vault: it is so at home (Spec 07)                import:not_so
  3c  no input is immutable                                            object:immutable_consumed
  3d  outputs: version, id not in use                                  object:invalid_version | object:already_exists
  3e  new programs                                                     predicate:programs_closed | predicate:invalid_program
  3f  new definitions (§1.2)                                           resource:* | predicate:unknown_program
  3g  each output's program is known and its allocation names a
      predicate-guarded input                                          predicate:unknown_program | intent:bad_allocation
  3h  revocations, spend, withdraw and act uses, owners, deltas, limits (§1.5)   capability:* | auth:missing_owner_signature
Stage 4  Conservation, whatever any predicate says (§2.3)
  4a  value                                                            conservation:*
      each take in order: who says it signs; they are the row's
      owner and not bound, or its terms allow it; enough is left
                                      row:not_signed | row:not_allowed | row:too_little
      everybody is paid what their rows and wants say                  row:underpaid
  4b  each withdrawal, and each take from a balance, is covered by the
      balance before the transition                                    account:insufficient
  4c  each capability an output carries (§1.5, Issue)                  capability:*
Stage 5  Predicates
  5a  redeemers match the required list                                predicate:missing_redeemer | predicate:unexpected_redeemer
  5b  each in order: datum and redeemer types, context size, fuel,
      verdict                predicate:bad_datum | predicate:bad_redeemer | bounds:exceeded |
                             predicate:fuel_exhausted | predicate:rejected(<code>)
  5c  each finding among the statements, by its evidence (Spec 07)      finding:mismatch | finding:not_found
Stage 6  Commit: inputs move from objects to consumed; balances, rows, outputs, programs, definitions, supply, units, grants,
         intentions, used imports, the receipt and the request are written.
```

* Every predicate of a transition sees the same immutable context. There are no calls, no callbacks and no writes, so there is no reentrancy.
* A code from a predicate is `predicate:rejected(n)`; the module's kit names it.
* Anything thrown that is not a rejection is a host fault. It escapes the kernel and is never recorded as a refusal.
* `fuelUsed` is what the transition counts (below) and the steps of the predicates run, on refusal too. Chronolog meters the fact's own fuel.
* **Imports** show something of another ledger's state, on the word of the committee that signed it ([Spec 06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md)). An import authorizes nothing by itself: the predicate it names judges what it says and whether to believe that committee.

#### What a transition counts
Everything whose size the sender chooses costs replicas work, not only predicates. So all of it has a price, in the unit of one predicate step, and the binding's `maxFuel` bounds the sum
(`packages/ledger-program/src/work.ts`, `formal/lean/ChronologLedger/Work.lean`, `crates/ledger/src/work.rs`):

| What | Price |
|---|---:|
| The transition itself, with its receipts | 2,000 |
| Each byte of the intent, the keys, the statements and the imports. Every signature brings 3,309 of them | 1 |
| Each byte of evidence | 3 |
| Each row of a few hundred bytes: a withdrawal, a row, a take, a want, a resource entry of an output, a delta and each unit it mints or burns, a definition, an import | 1,000 |
| Each object or capability named: an input, a reference to an object, an output, a use, a delta, a revocation | 10,000 |
| Each redeemer, for the program it runs and what the program is shown; each program added | 40,000 |
| Evidence that shows a step or a refusal of another ledger ([Spec 07](07-DISPUTES.md)): what that transaction counts by this table, with the fuel limits of its redeemers | at most 4,000,000 |
| Each step of a predicate ([Spec 04 §3.2](04-EXECUTABLE-TRANSITION-SEMANTICS.md)) | 1 |

* **All but the steps is known from the bytes**, before anything is looked up. So rows that turn out not to be there cost the same, and so do those of a transition that is refused later.
* **Two limits in stage 1.** `declaredBounds.maxFuel` is the signers' own, for the steps of their predicates. The binding's is the ledger's, for everything. The kit refuses to sign what counts more than that.
* **A shown step costs what it says itself.** Whoever says too little shows a step that its own ledger refuses. It costs no more than 4,000,000, the most a checkable ledger allows, so that a refusal of a transaction that asks for more can still be shown.
* **`workBound`** is the most a transition can count, told from its bytes whatever they are. Whoever orders keeps the sum of these in bounds for each batch and each author. That decides when something gets in, and never what comes out. Two theorems belong to it: nothing past stage 1 counts more than the binding allows (`fuel_bounded`), and nothing at all counts more than its bound (`bound_holds`).
* **What a unit is worth** is measured, not proved. `conformance/work.test.ts` runs the transitions of `bad-transactions.ts`, made to take as much as they can for what they count, through the rules' metered module. The worst takes 435 instructions a unit, an everyday transition 40 to 60. A replica stops one at 2,000 a unit, which leaves room of more than four times.
* The default is 10,000,000, and 4,000,000 for a checkable ledger. The largest honest transition known counts about 3,000,000: eight imports, each signed by a committee of 58.

---

### 2.3 The Conservation Checker

`checkConservation` (`packages/ledger-program/src/conservation.ts`) runs before any predicate and does not depend on one.

1. **Entries** of inputs, outputs and deltas are sorted by resource, unique, defined, of the definition's kind, and not empty (`conservation:duplicate_resource`, `unsorted_resources`, `unknown_resource`, `wrong_kind`, `zero_dust`, `unsorted_units`).
2. **Fungible:** for each resource $a$, in checked `U256` (`conservation:u256_overflow`), $C(a) + W(a) + M(a) = O(a) + B(a)$: consumed plus withdrawn plus minted equals created, payments into accounts included, plus burned (`conservation:mismatch`).
3. **Units:** the same for each unit, with each side at most one (`conservation:duplicate_unit`).
4. **Supply** follows the deltas. Burned never exceeds minted, circulating never exceeds `maxSupply` (`conservation:cap_exceeded`), and a `fixed` resource changes only where it is defined (`conservation:supply_fixed`).

---

### 2.4 Output Allocation, and Escrow as a Module

#### One output settles at most one input
If each escrow looked for its payout among all outputs, two escrows of 100 owed to Bob could both accept the same 100. So every output has `allocatedTo`: one predicate-guarded input, or none. A predicate counts only the outputs allocated to its own input, and since an output names at most one, no payment is ever counted twice. A guard that counts what comes into an *account* sees the sum and not the outputs, so it must ask that no output is allocated at all, or it counts what another guard's input owes there (`settlesNothing` in the kit). Any number of escrows, swaps and ordinary inputs may then share a transition. Predicates still see every output, for rules that concern them all.

#### Escrow
Escrow is a predicate in `@chronolog-ledger/kit` (`packages/kit/src/escrow.ts`), built only from the mechanisms above. [Spec 04 §6](04-EXECUTABLE-TRANSITION-SEMANTICS.md) works it out.

```ts
interface EscrowTerms { buyer: Bytes32; seller: Bytes32; arbiter: Bytes32 | null; asset: ResourceEntry; deadlineMs: U64 }
interface EscrowAgreement extends EscrowTerms { documentDigest: Bytes32 }   // the payload of the signed statement
```

The object is `sharedByPredicate`. Its datum is the terms and the digest of the agreement, a statement of type `chronolog-ledger/kit/escrow/agreement/v1` signed by buyer and seller.

| Action | Requires | Pays |
| :--- | :--- | :--- |
| `Lock` | an asset, distinct parties, before the deadline, the buyer's signature (1002); the agreement with equal terms (1003); a fresh shared object holding exactly the asset (1004) | — |
| `Release` | before the deadline (1005); the buyer signs, or the arbiter does, or someone uses an `ActCap` the arbiter granted with scope `escrow.release` (1006) | the seller, exactly the asset (1008) |
| `Refund` | from the deadline on, or the seller signs (1007) | the buyer, exactly the asset (1008) |

An action on the wrong target is refused with 1001. The payout must be the outputs allocated to the escrow, `ownedByPrincipal` by the payee and without a capability. The arbiter decides by the authority the signed agreement gives them; no binding config is involved.

---

## 3. Execution Order (`P0.9`)

A ledger domain is a page-log domain on either lane ([Spec 02 §3](02-TEMPORAL-SEMANTICS.md)): transitions apply in the order Chronolog folds them, and count once in the domain's final prefix as decided by its declared finality verifier ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).

| Pattern | `OwnershipGuard` Touched | Agreement Mechanism |
| :--- | :--- | :--- |
| Definitions, agreements, receipts | `immutable` (read-only) | Content-addressed record |
| Transfers, coin merges, capabilities | `ownedByPrincipal` / `ownedByPredicate` | The domain's declared finality verifier (`anchor-quorum`: `decideDomain`) |
| Escrows, registries, capped supply | `sharedByPredicate` | The domain's declared finality verifier (`anchor-quorum`: `decideDomain`) |

---

## 4. Economic Interpretation of Forks, Issuance & Authorized Migration

### 4.1 Preserving Unrestricted Forkability Without Corrupting External Claims

Chronolog's fork model (`docs/FORKS.md`) guarantees that any participant can fork any log (`branchId ≠ parentId`) with an authenticated fork origin and perform an unrestricted genesis rewrite. That property is vital for local-first sovereignty, software evolution, forensic auditing, and escape hatches—and **must remain unrestricted**.

However, **general-purpose forkability and preservation of externally redeemable economic claims are separate guarantees.** Reproducing a balance sheet on a child branch never automatically entitles holders of child balances to redeem collateral, fiat, goods, or bridge escrows controlled by the parent log's redemption authority.

---

### 4.2 Five Distinct Economic Identities

| Identity | Normative Definition | Where It Lives | Changes on Unrestricted Fork? |
| :--- | :--- | :--- | :--- |
| **1. `ResourceId`** | `SHA-256("chronolog-ledger/resource/v1" \|\| originLogId[32] \|\| encodeUtf8LenPrefixed(originDomainId) \|\| issuerPrincipalId[32] \|\| salt[32])` (matches §1.2 & [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) | Immutable `ResourceDescriptor` in the `definitions` table of the ledger tables tree (§1.3) | **No** for copied descriptors; **Yes** (`originLogId = branchId`) for newly minted child assets |
| **2. `ResourceRepresentation`** | Concrete `VersionedObject` records in the `objects` table, committed by the tables root (§1.3) | `(logId, domainId)` ledger tables tree | **Yes** — child branch holds a separate representation under `branchId` |
| **3. `IssuanceAuthority`** | Principal(s), Datalog policy, or `MintCap` holder authorized to issue canonical units and sign `MigrationDirective`s | Origin `authority` domain & `MintCap` objects | Controlled by issuer ML-DSA-65 keys, independent of third-party forks |
| **4. `RedemptionAuthority`** | Off-log custodian, legal issuer, parent settlement vault, or counterparty honoring `ResourceRepresentation` for external value | External policy, parent vault, or what a counterparty accepts | **Never** automatically transfers to a child fork |
| **5. `RecognizedSettlementHistory`** | Exact `(logId, domainId, genesisHash, domain declaration)` recognized by a `RedemptionAuthority` or verifier | The pins of whoever relies on it ([Spec 01 §3](01-COMPUTATION-AND-EVIDENCE.md)) | Remains pinned to `parentId` unless updated by an **Authorized Migration** |

Identities 1 and 2 are in code (§1.2, §1.3). Identities 3–5 are roles a verifier's policy names; they have no code type, and `MigrationDirective` (§4.3) is a design.

---

### 4.3 Four-Way Classification of Fork & Continuity Operations

| Operation | `branchId` vs `parentId` | Purpose | Effect on Parent `RedemptionAuthority` | Required Authorization |
| :--- | :--- | :--- | :--- | :--- |
| **1. Application Fork** | `branchId ≠ parentId` | Independent software/reducer evolution, feature branching, private customization | **None.** Child representations carry zero claim on parent redemption. | Anyone (unrestricted Chronolog fork) |
| **2. Audit Fork** | `branchId ≠ parentId` | Reproducing historical state, regulatory audit, dry-running `CRL` upgrades or counterfactuals | **None.** Simulation / inspection only; non-redeemable. | Anyone (unrestricted Chronolog fork) |
| **3. Economic Fork** | `branchId ≠ parentId` | Deliberate community split creating independently valued successor assets | **None** on parent's `RedemptionAuthority`. Parent and child trade solely under voluntary counterparty recognition. | Anyone (economic value determined solely by voluntary recognition) |
| **4. Authorized Migration** | `branchId ≠ parentId` | Planned transition of canonical economic recognition to a successor log (e.g., cryptographic suite upgrade or domain consolidation) | **Transfers recognition** cleanly at the exact cut `cutoff`, carrying over consumed-claim tombstones, honored redemptions, and open obligations while terminating post-cutoff `parentId` recognition. | Authenticated **`MigrationDirective`** signed by `IssuanceAuthority` / `RedemptionAuthority` and accepted by whoever relies on it |

#### Working Schema for `MigrationDirective` & Consumed-Claim Continuity (`§4.4`)

An Authorized Migration needs more than a cut: if previously honored redemptions, consumed `(objectId, version)` markers, used foreign imports, open escrows or unreleased effects were dropped at migration, historical claims could be replayed on the successor log or open obligations silently orphaned. Therefore `MigrationDirective` explicitly commits **consumed-claim and obligation continuity**:

```ts
// Design (Phase 1–2): no code type
interface MigrationDirective {
  resourceIds: Bytes32[];
  fromLogId: Bytes32;
  fromDomainId: string;
  cutoff: { throughMs: U64; tablesRoot: Bytes32 }; // The final cut and the state there, where parent recognition freezes
  toLogId: Bytes32;
  toDomainId: string;
  toGenesisHash: Bytes32;                     // Must match a fork origin that commits the cutoff and the carried state below
  carriedState: {
    tablesRoot: Bytes32;                      // Ledger tables root at the cutoff (§1.3): live objects including open
                                              // escrows & capabilities, consumed markers, used imports, definitions, supply
  };
  effectiveAtAuthorityCutMs: U64;
  authoritySignatures: Array<{ principalId: Bytes32; mldsa65Sig: Bytes }>;
}
```

**Continuity Invariant:** A `RedemptionAuthority` accepts `MigrationDirective` ONLY if:
1. `toGenesisHash` initializes `toDomainId`'s genesis ledger topic state with `carriedState.tablesRoot`, equal to `cutoff.tablesRoot`, and with the parent topic state's effect intentions not yet released at `cutoff` (the topic JSON, §1.3; no separate digest is defined);
2. No redemption, `importId` or `(objectId, version)` already in the `imports` or `consumed` table under `carriedState.tablesRoot` can be honored again on `toLogId`;
3. Open escrows and unreleased effects at `cutoff` remain live and enforceable on `toLogId`;
4. Recognition of any transition on `fromLogId` strictly after `cutoff` is permanently terminated.

### 4.4 Normative Fork Non-Redemption Rule

> **Rule (Fork Non-Redemption):** An unrestricted Chronolog fork (`branchId ≠ parentId`) may reproduce any parent balance sheet for auditing, experimentation, or independent community continuation, but **never** automatically mints externally redeemable claims against `parentId`'s `RedemptionAuthority`. Every import ([Spec 06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md)) names its source log and domain in its id, and the state it is shown under names them too; a `RedemptionAuthority` compares them with its `RecognizedSettlementHistory` and accepts a different `branchId` **only** upon verifying an explicit `MigrationDirective` that simultaneously bounds recognition of `parentId` at `cutoff` and preserves consumed-claim, redemption, and obligation continuity in `toGenesisHash`.

---

## 5. Wallet & UX Ergonomics (Account-Shaped Views over Versioned Objects)

The kernel's accounts (§1.3) already are simple balances: paying from one needs no coin selection, change or consolidation. Objects remain for value under a predicate, units, and value that must be spent as a whole. This section covers a wallet that shows both; it is a design: no wallet exists in this repository. A wallet would layer account-shaped views on versioned objects with Chronolog's reactive view primitives (`createViewStore`, `createLiveView` in `@chronolog/peer-session`) over `LedgerSession` reads (`read`, `readFinal`, the reducer's `object`, `grant`, `supply` and `receipt` queries), preserving structural linearity underneath.

### 5.1 Evidence-Partitioned Aggregated Balances

The wallet indexes live objects in each domain owned by `principalId` (or controllable via an owned `SpendCap`) and exposes an account-shaped summary kept apart per domain and by how final it is (`factStatus`, `readFinal`):

* **`confirmedBalance(domainId, resourceId)`:** Sum (`U256`) of unencumbered `ownedByPrincipal(principalId)` objects whose creating transitions are final in their domain.
* **`provisionalBalance(domainId, resourceId)`:** Net delta of locally authored or unsettled incoming/outgoing transitions (`provisional`).
* **`escrowedBalance(domainId, resourceId)`:** Funds locked in `sharedByPredicate` escrows or `ownedByPredicate` objects (surfaced separately with deadlines and counterparties so locked funds are never confused with freely spendable cash).
* **`spendableObjects(domainId, resourceId)`:** Live unencumbered object list and fragmentation count (`N_live`) driving coin selection and consolidation.

### 5.2 Deterministic Coin Selection, Witness Assembly & Dry-Run

For a transfer or an escrow funding, a wallet would:

1. **Coin Selection Strategy:**
   * *Exact-match fast path:* Prefer a single unencumbered `ownedByPrincipal` object with `amount === target` (eliminates change output).
   * *Bounded subset / Branch-and-Bound:* Select the minimal set of confirmed objects minimizing excess change within the kernel's `MAX_TX_INPUTS` (32).
   * *Consolidation-opportunistic:* When `N_live` exceeds a configurable high-water mark (e.g., `> 16` small objects), fold 1–2 small objects into `consumedInputs`.
2. **Parallel Offline Preparation:**
   * Maintaining a small pool of disjoint unencumbered coin objects (e.g., 2–4 objects) allows a phone and laptop to author concurrent `IntentBody`s offline without nonce collisions; all resulting transitions become final in the domain's final prefix without conflicting on inputs.
3. **Non-Circular Construction & Local Dry-Run:**
   * The wallet constructs `IntentBody` (with `requiredSigners`, `ProposedIdentity`, `outputOrdinal` refs, and `redeemersByTarget`), computes `txId` and `sigPayload`, shows it to its person and enters it, which signs it (§2.1). Others whose signature it needs sign the 32 bytes of `sigPayload` with ML-DSA-65. `LedgerSession.submit` already simulates the fact on the replica's current state before authoring it (`simulateCommand`), which runs the same kernel and reports a deterministic rejection; it uses that simulation to find the effects the fact must release.

### 5.3 Background Object Consolidation & Dust Hygiene

* **Periodic Consolidation:** When `N_live(resourceId)` exceeds threshold, the wallet proposes a self-transfer `TransitionIntent` in the domain consolidating up to `K_max` small objects into a small target pool.
* **Dust Avoidance:** Because the kernel forbids `amount === 0` (`conservation:zero_dust`), the wallet never emits zero-value change outputs.

---

## 6. Formal Verification Obligations (Lean 4 & TLA+)

Lean 4 proves properties of the deterministic transition over the executable model; TLA+ proves properties of replicas and quorums. Phases are those of [Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md).

### 6.1 Core Theorems

All are stated for every predicate interpreter, so none depends on what a predicate does.

**T1, conservation.** For every accepted transition and fungible resource, live objects before plus mints equal live objects after plus burns. For every unit, the same with each side at most one. No unit is minted twice in a domain's history.

**T2, single use.** Over any run of transitions, no `(objectId, version)` is consumed twice, no `immutable` object is consumed, and no transition id is accepted twice. *Distributed (TLA+):* under an anchor policy with quorum $q$, total weight $W$ and faulty weight $f$ with $2q > W + f$, no two honest replicas hold conflicting final prefixes (`AnchorFinality.tla` upstream, `formal/tla/AnchorConsumption.tla`), so none consumes one version in two transactions.

**T3, authority.** For every accepted transition:
1. Each `ownedByPrincipal` input is authorized by its owner's signature or by uses of `SpendCap`s for each of its resources, and each required predicate accepted.
2. A delegated capability permits nothing its parent does not.
3. Over any run, the total used under a capability with a `total`, its descendants' uses included, is at most that `total`, and the use in one period at most the period's amount.
4. Once a capability is revoked, no later transition uses it or anything below it.
5. No output is allocated to two inputs, and the effects are exactly the guarded consumptions.
6. A rejected transition returns the input state.

**T3, escrow.** An accepted release pays exactly the asset to the seller and an accepted refund exactly the asset to the buyer, whatever else the transition contains.

**T4, forks.** Nothing that exists only under `branchId ≠ parentId` is taken for `parentId`: an import names its source, and a contract compares it with the one in its terms. Only an authenticated `MigrationDirective` changes that (§4.3). Then nothing on `parentId` after the cutoff counts, nothing consumed before it can be used again, and open obligations stay enforceable. The directive is a design without code.

### 6.2 Verification Matrix

| Theorem | Tool | Assumes | Phase |
| :--- | :--- | :--- | :--- |
| T1, T2 (local), T3 | Lean 4 | Strict Ledger CBOR; unforgeable ML-DSA-65; the total CRL evaluator | 0–2 |
| T4 | Lean 4 | collision-resistant SHA-256 | 1–2 |
| T2 (distributed) | TLA+ | `2q > W + f`; unforgeable ML-DSA-65 | 4 |

### 6.3 Mechanization Status (`formal/lean`)

Lean 4.36, no Mathlib. The model is the kernel's five stages with the TypeScript kernel's check order and refusal codes (`Kernel.lean`), compared with it transition by transition ([Spec 04 §6.4](04-EXECUTABLE-TRANSITION-SEMANTICS.md)). The proofs are about that model. "Proved" means Lean checked it without `sorry`; `CheckAxioms.lean` goes through everything in the library and fails if anything uses more than `propext`, `Classical.choice` and `Quot.sound`, or if a main theorem is gone. A theorem can also be true and say nothing, because nothing meets what it assumes. So `formal/lean/Checks` applies main theorems to examples, with real hashes, and works out each assumption; `CheckAxioms.lean` lists those that have no example yet.

| Obligation | Lean name (file) | Status |
| :--- | :--- | :--- |
| T1, amounts, in objects and accounts together: held after + burned = held before + minted | `state_conservation`, over a run `run_conservation` (`History.lean`) | proved |
| T1, units: the same as a permutation of unit ids | `units_conserved` (`History.lean`) | proved |
| T1, no unit is minted twice in a run, nor one already recorded | `unit_minted_once` (`History.lean`) | proved |
| The ledger's invariant (one live object per id, one row per account, no unit held twice, supply records equal to what objects and accounts hold) holds after any run | `good_next`, `good_run` (`History.lean`) | proved |
| T2, no object version is consumed twice in a run, nor one consumed before it | `consumed_once` (`History.lean`) | proved |
| T2, no `immutable` object is consumed | `read_ok`, field `spendable` (`History.lean`) | proved |
| T2, no plan is accepted twice, so no transition is | `accepted_once` (`History.lean`) | proved |
| T2, distributed: two quorums share an honest signer | `weighted_quorum_intersection`, `weighted_quorum_honest` (`WeightedQuorum.lean`); the protocol in TLA+ | proved; model-checked |
| T3.1, every required signer signed, under a key not revoked | `signers_signed` (`Authorization.lean`) | proved |
| T3.1, the owner of each owned input signs, or let every resource in it go through a `SpendCap` they granted | `owners_authorize` (`Authorization.lean`) | proved |
| T3.1, the owner of each account withdrawn from signs, or is an object whose predicate accepted that withdrawal, or a `SpendCap` they granted covers exactly that withdrawal | `withdrawals_authorize` (`Authorization.lean`) | proved |
| A new root allowance or power to act was signed for by its grantor, or accepted by the predicate of the object it is over; a revocation by one of those who granted or handed on the capability or an ancestor | `grants_by_leave`, `revocations_by_leave` (`Authorization.lean`) | proved |
| After any run, an allowance over anyone's belongings permits no more than one the ledger started with or one granted by such leave | `allowances_by_leave` (`Authorization.lean`) | proved |
| What an object gives up from its accounts is charged to nobody's capability | `object_draw_uncharged` (`Authorization.lean`) | proved |
| T3.1, a balance falls only through such a withdrawal | `balance_falls_by_leave` (`Authorization.lean`) | proved |
| A withdrawal is covered by the balance from before the transition, whatever the transition pays in | `withdrawals_covered` (`Authorization.lean`) | proved |
| A balance changes by exactly what is withdrawn from it and paid into it; no other account changes | `accounts_exact` (`Authorization.lean`) | proved |
| T3.1, every required predicate accepted; a guarded input is consumed only if its own did | `runPredicates_ok`, `required_judged`, `guarded_accepts` (`Settlement.lean`) | proved |
| T3.2, a delegated capability permits nothing its parent does not; a successor carries its capability unchanged | `delegation_narrows`, `successor_unchanged` (`GrantHistory.lean`) | proved |
| T3.3, use over a run is within `total`, and within a period's amount in each period, descendants included | `total_never_exceeded`, `period_never_exceeded` (`GrantHistory.lean`) | proved |
| T3.3, what is withdrawn from accounts under a capability is within both, too | `withdrawals_within_limits` (`Authorization.lean`) | proved |
| T3.4, a revocation holds within its own transition and ever after, for all below it | `revocation_immediate`, `revoked_never_used` (`GrantHistory.lean`) | proved |
| T3.5, an output is allocated to at most one input, which a predicate guards; the effects are exactly the guarded consumptions | `allocation_unique`, `effects_exact` (`Settlement.lean`) | proved |
| T3.6, a refused transition leaves the state as it was | `refused_unchanged` (`History.lean`) | proved |
| A transition names its own ledger, and creates objects of that ledger only | `transition_stays_home` (`History.lean`) | proved |
| T3, escrow: exact payment, whatever else the transition contains | `escrow_settles` (`EscrowProofs.lean`; Spec 04 §6.3) | proved |
| Vesting: a claim is signed by the beneficiary and leaves at least what has not vested under the same guard and terms; a cancellation is signed by the canceller the terms name and pays the beneficiary alone, at least all it held but what has not vested; what has vested stays vested | `vesting_keeps`, `unvested_falls` (`VestingProofs.lean`) | proved |
| A statement a transition relies on was signed by all its signers, for this ledger | `statements_signed` (`Authorization.lean`) | proved |
| Treasury: it is spent, its accounts drawn on, and allowances over them granted or revoked only when members who together weigh at least the threshold signed the transition or approved its plan | `treasury_agrees` (`TreasuryProofs.lean`) | proved |
| Motion: all it holds goes to the payee, before it closes and with the consent of members of enough weight, or back, after it closed or with the payee's signature | `motion_settles` (`TreasuryProofs.lean`) | proved |
| Offer: its maker signed, or it was taken before it expired and what is allocated to it is the maker's alone and holds exactly the price | `offer_pays` (`OfferProofs.lean`) | proved |
| Order: its maker signed, or a part was sold before it expired, the rest stays on offer under the same guard and terms, and the maker received at least what that part costs at the rate | `order_pays` (`OfferProofs.lean`) | proved |
| Office: what a treasury's members decide, as many different people as the threshold who have the role on the log signed or approved the plan; nobody counts twice | `office_agrees` (`OfficeProofs.lean`) | proved |
| Hold: until it expires nothing happens to it without the payee's signature; from then on all it holds goes to the payer. Its `reference` (32 bytes, optional) tells the payee what it is for, and no rule reads it | `hold_settles` (`HoldProofs.lean`) | proved |
| Person: only a device acts in the account's name, and the account goes on in one of six ways; every device stays on it unless a device and enough of the people chosen for recovery agree, or a change has waited its time; a new change is not ready before the wait | `person_acts`, `person_stays` (`PersonProofs.lean`) | proved |
| Vault, payouts: money leaves only for a believed exit, or by the final state once closing has run out, and pays whom the exit or deposit names; nothing else moves with it | `vault_pays`, over a run `final_pays` (`VaultProofs.lean`; Spec 06 §1.4) | proved |
| Vault, no other way out: the guard accepts no grant or revocation; nobody ever has an allowance over a vault's accounts, and every withdrawal from them is one the row above describes | `vault_grants_nothing`, over a run `never_lent`, `only_backed` (`VaultProofs.lean`) | proved |
| Vault, once: no two payouts in a run rest on the same row of the other ledger or the same deposit; after closing, an account there is paid at most once, exactly what the final state says it holds | `paid_once`, `claim_paid_once` (`VaultProofs.lean`) | proved |
| Vault, cover: what an account paid out and still holds is what it held and took in | `vault_covers` (`VaultProofs.lean`) | proved |
| Vault, messages: a deposit is announced once, for what was paid in, within the limit, and never for what something else owed the vault; an exit for no more than was burned; exits are never consumed | `deposit_backed`, `exit_burned`, `announced_stays` (`VaultProofs.lean`) | proved |
| Vault, closing: only a later state replaces the one shown; once closing has run out, no transition changes the vault | `vault_changes`, `final_state_stays` (`VaultProofs.lean`) | proved |
| Vault, committees: whom a vault or peer believes changes only by a handover for it, which members of more than two thirds of the weight of the committee it believed signed with their keys; `era` grows by one with each, and each counts once, in its turn. No state a vault notes, by a handover, by one shown or by one it starts closing with, is later than the time of the transition | `vault_changes`, `peer_changes`, `handover_signed`, `era_grows`, `handed_in_turn` (`VaultProofs.lean`) | proved |
| Vault, origin: every live peer descends from one at the start of the run, every live vault from one there or an opening in the run | `peers_descend`, `vaults_descend` (`VaultProofs.lean`) | proved |
| Checked vault: with someone watching, every payout is of a row in a state the other ledger's rules lead to from where its founder began, a question about a request is answered only by a state that refuses it, and no vault goes by a post before its time | `pays_by_the_rules`, `stood_true`, `omitted_refused`, `stood_in_time` (`CheckedProofs.lean`), over `claim_true`, `false_claim`, `refused_by_rules`, `found_itself`, `so_was_held` (`Disputes.lean`); Spec 07 §11 says what they assume | proved |
| Every import of an accepted transition was signed by more than two thirds of the committee it names, and its row is in every state with the signed root, or missing from every one | `imports_attested`, `import_is_a_row` (`ImportHistory.lean`) | proved, for any commitment to tables that is sound (`Commitment`, `Tables.lean`); the prolly tree and the state tree are |
| A prolly proof the kernel accepts says what is true of the tree's entries: the key has that value, or no entry has the key | `proof_sound` (`ProllyPath.lean`) | proved of Lean's transcription of Chronolog's verifier; `conformance/prolly-parity.test.ts` compares the two on real and changed proofs |
| State tree: a witness that is accepted for a root shows what the whole state holds, or says that a part is missing; two witnesses never answer differently | `read_sound`, `answer_or_missing`, `one_answer` (`StateTreeSound.lean`) | proved of Lean's transcription of Chronolog's format; `conformance/state-tree.test.ts` compares it with Chronolog's vectors |
| State tree: an edit through a witness gives the root the whole state would get, and one it refuses the whole state refuses; the order of the edits does not matter | `edit_sound`, `refusal_sound`, `one_next`, `edits_any_order` | proved |
| State tree: states with one root are the same, and a state has the same root however it came about | `one_root_one_state`, `one_content_one_root`, `map_rebuilt` (`StateTreeContent.lean`) | proved |
| State tree: a row a witness shows is a row of the ledger, one it shows missing is missing, and ledgers with one root have the same rows | `row_sound`, `one_root_one_ledger` (`StateTreeRows.lean`) | proved |
| Private states: a private state is the public one with a blind over each part, before and after every edit; no other secret makes an edit | `treeOf_veiled`, `veiled_edited`, `one_private_state`, `other_secret_refused` (`StateTreeBlind.lean`) | proved |
| Private states, for a judge: if the keys cover an edit, a refusal is the refusal of the public edit, whoever made the keys; a root is that of the public edit's state under its blinds, if the keys are the state's | `covered_edit`, `private_verdict`, `one_cover` (`StateTreeJudge.lean`) | proved |
| Each import is used up only for the object, account owner or resource whose predicate it names, and that predicate accepted | `import_judged` (`ImportHistory.lean`) | proved |
| Nobody acts twice on the same import in a run, whichever cut, committee or signatures proved it | `import_used_once` (`ImportHistory.lean`) | proved |
| A `predicate-controlled` supply changes only through mints and burns its policy accepted | `predicate_decides_supply` (`PolicySupply.lean`) | proved |
| T4, what a committee signs of a fork is never what is signed of the original, so no fork's certificate counts for a contract that names the original | `fork_non_redemption`, `signed_one_way` (`Forks.lean`) | proved |
| T4, `MigrationDirective` | none | open: a design without code |
| Every genesis `genesisState` accepts, with programs, resources, accounts and objects, satisfies the invariants the run theorems start from | `genesis_sound` (`Genesis.lean`) | proved |

Assumed, not proved:

* **Hashes.** `good_run` and what follows from it assume that the ids one transition derives for its own fresh outputs differ (`NoFreshCollision`). `escrow_settles` assumes that the ledger's program under the guard's reference is the escrow program. The vault theorems assume that of the vault program at the start (`Installed`, which `genesis_installed` gives for a genesis), and that no other program published has its hash (`Genuine`). `claim_paid_once` also assumes that no two domain names among the imports share a hash. `never_lent` and `only_backed` assume that no other object a transition loads, and no key, hashes to the principal of the vault's accounts, and that no allowance over them exists at the start (`Apart`, `Unlent`). `proof_sound`, and through it the state part of `imports_attested`, assumes that among the strings hashed in building the tree and in checking the proof, no two different ones have the same SHA-256 (`NoCollision`). The theorems on the state tree assume the same of BLAKE3 with the key of each use, for what is hashed for the states and witnesses in question. No theorem assumes that a hash has no collisions at all: every hash has some.
* **32 zero bytes.** The state tree writes an empty part as 32 zero bytes. Its theorems assume that nothing hashed for the states and witnesses in question hashes to that (`NoCollision.notEmpty`). This is an assumption of its own. It does not follow from there being no collision, but finding such an input is as hard as finding one for any other digest.
* **Whether a witness is large enough.** Whoever makes a witness records what a run reads. That this is enough for the one who checks it is not proved, only compared. If it were not, a true step would be answered with `missing`, and never a false one accepted.
* **Time.** `final_state_stays` and what rests on it assume that transitions after closing ran out are not dated before that. The Lean model takes each transition's time from its context.
* **Signatures.** The verifier is a parameter, so a theorem says that a signature verified, not that it cannot be forged.
* **What a committee signs.** `imports_attested` speaks of the states whose tables have the signed root. A committee can sign 32 bytes that are the root of none, and a path made for them can be accepted; that is part of what believing a committee means.
* **The starting state.** The run theorems assume `Good`, and for capabilities `Rooted` and `Bounded`, of the first state. `genesis_sound` gives all three for a state `genesisState` made, and each accepted transition keeps them. A replica follows a ledger only if the initial state its binding signs is one `genesisState` makes (`isGenesisState`, checked by `LedgerSession.registrationRefusal`), so whoever binds a ledger cannot start it with value nobody issued. `isGenesisState` itself is tested, not modelled in Lean.

---

## 7. Cross-Specification Interfaces

* **Upstream Chronolog & Registry ([00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md)):** Imports the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the domain declaration (§3.1), anchor finality (§3.3), and from the port-branch items (§5.2) `CR-3`'s `principalIdSync` (32-byte `principalId`) and `CR-7` (weighted anchors). The ledger does not use `CR-2`: its commitment is the tables root inside its topic state.
* **Why to believe a state ([01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md)):** what a wallet shows as final, and what a `RedemptionAuthority` recognizes, goes by the ways and rules there.
* **Time & Recovery ([02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md)):** Every bound, deadline and period compares with the fact's `effectiveTimeMs` (its signed author time). The authority cut is the one the binding config pins. Local dispatch never affects finality.
* **Execution ([04-EXECUTABLE-TRANSITION-SEMANTICS.md](04-EXECUTABLE-TRANSITION-SEMANTICS.md)):** Imports the types above, and defines the CRL language, the context predicates see, both engines, their exact cost, and the escrow example.
* **State & Witnesses ([05-AUTHENTICATED-STATE-AND-WITNESSES.md](05-AUTHENTICATED-STATE-AND-WITNESSES.md)):** Imports the contents of the tables (§1.3), and defines the topic's storage, the tree, proofs and witnesses.
* **Composition ([06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Imports the consumption effect (§1.3), statements (§2.1) and `MigrationDirective` (§4.3), and defines imports, what a committee signs, the golden vectors and the roadmap.
