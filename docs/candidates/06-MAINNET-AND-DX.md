# 06 — Mainnet Constitutional Genesis, Governance, Full-Stack DX & Verification Matrix

**Status:** Draft Specification v0.1 (Implementation-Ready)  
**Depends On:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md) (Frozen Cross-Spec Contracts), [01-TOTAL-CONTRACTS.md](01-TOTAL-CONTRACTS.md), [02-LEDGER-VM.md](02-LEDGER-VM.md), [03-CONSENSUS-AND-CENSORSHIP.md](03-CONSENSUS-AND-CENSORSHIP.md), [04-MESH-L2-BRIDGES.md](04-MESH-L2-BRIDGES.md), [05-PQ-ZK-LAYER.md](05-PQ-ZK-LAYER.md), and Chronolog's [VERIFICATION.md](file:///home/werg/chronolog/docs/VERIFICATION.md) & [TEMPLATES.md](file:///home/werg/chronolog/docs/TEMPLATES.md).  
**Scope:** Constitutional genesis for Chronolog Mainnet, timelocked proof-carrying governance (`$gov`), unified full-stack developer experience (Frontend ↔ QuickJS ↔ Lean/Rust), local multi-log mesh devnet, workspace package graph, parallel Wave 0/1/2 execution plan, and the 4-layer release qualification matrix.

---

## 1. Chronolog Mainnet Constitutional Genesis

Chronolog Mainnet is **not** a special-cased blockchain hardcoded into protocol libraries. Every ledger, consensus, mesh, and ZK package in `chronolog-ledger` is log-agnostic; **Chronolog Mainnet (`chronolog-mainnet-v1`)** is simply the canonical zero-trust public L1 genesis configuration instantiated on top of Chronolog's deterministic runtime.

### 1.1 Constitutional Posture & Invariants

| Dimension | Mainnet Setting | Security Rationale |
| :--- | :--- | :--- |
| **Execution Environment** | `executionEnvironment: 'on-log'` | Permanently forbids out-of-band/ambient host inputs; required for prefix-stable BFT settlement (`'bft-prefix'`). |
| **Log Visibility** | `privateLog: false` | Public zero-trust L1 state so any replica can audit solvency, consensus, and bridges. Still supports threshold-encrypted mempool envelopes (`chronolog-encrypted-tx/v1`) for MEV resistance and private side-log/L2 anchoring (`$l2`, `$peers`, `chronolog-shielded-note/v1`). |
| **Interpreter Mode** | `mode: 'append-only'`, `settlementOrder` | Height-monotonic SMR batch ordering; zero rewinds of settled heights; `stability: 'prefix'`. |
| **Checkpoint Trust** | `checkpoints: { trust: 'none' }` (full nodes) or **STARK-verified state roots** (fast/light sync) | Mainnet has no trusted owner/admin checkpoint signer. Full nodes replay from genesis or verify a `chronolog-stark-proof/v1` (pinned `chronolog-stark-vk/v1`) proving valid state transition from genesis `stateRoot` to target height (`'zk-final'`). Unverified snapshots remain `'provisional'` and never serve verified ledger reads or exports. |
| **Administrative Keys** | **Zero** (`members: []`, zero `administrator` entries) | No foundation, multisig, or key holder can unilaterally upgrade reducers, mint native currency, freeze arbitrary accounts, or alter `$admission`. |
| **Write Admission** | Open public writes gated by `UP-3` `precheckOp` + constitutional `$admission` | Any ML-DSA-65 keypair with sufficient native balance in `$assets` to cover `$fees` base + priority fee and the expected monotonic author nonce may submit transactions. |
| **Cryptographic Suite** | Pure PQ: ML-DSA-65, ML-KEM-768, SHA-256, Plonky3 + WHIR STARKs | Zero elliptic curves anywhere in genesis, validator keys, mempool encryption, or ZK proofs. |
| **Core Contract Rigor** | `chronolog-wasm/v2` (`ledger-strict`, `forbidFloats: true`, `closedImports: true`) compiled from Lean 4 `CTIR` (`chronolog-ctir/v1`) | Statically total, bounded, float-free execution with machine-checked `chronolog-proof-cert/v1` proofs verified on-log by `nanoda-lean4.wasm`. |

### 1.2 Exact Mainnet Genesis Configuration (`chronolog-mainnet-v1`)

Mainnet genesis is generated deterministically via Chronolog's `createLogGenesis()` so that every genesis validator and independent verifier derives the exact same canonical `logId = genesisLogId(encodedGenesis)`.

```ts
// packages/mainnet/src/genesis-config.ts
import type { CreateLogGenesisOptions } from '@chronolog/peer-session'
import type { ConsensusContract } from '@chronolog/authority/settlement'

export interface MainnetGenesisParams {
  readonly chainName: 'chronolog-mainnet-v1'
  readonly genesisTimestampMs: number
  readonly nativeAssetSymbol: 'CLG'
  readonly nativeAssetDecimals: 9
  readonly nativeInitialSupplyAtoms: string // U256 decimal string, e.g. '1000000000000000000' (1e9 CLG)
  readonly nativeMaxSupplyAtoms: string     // Constitutional hard cap sealed in $seals.paths
  readonly nanodaEngineRef: `cas:sha256-${string}` // Pinned NANODA_VERIFIER_DESCRIPTOR hash
  readonly ctirBuildEngineRef: `cas:sha256-${string}` // Pinned reproducible CTIR->wasm/v2 emitter
  readonly validators: readonly GenesisValidatorSeed[]
  readonly initialAllocations: readonly GenesisVaultAllocation[]
  readonly feePolicy: MainnetFeePolicySeed // chronolog-fee-policy/v1
  readonly starkVerifyingKeys: Readonly<Record<string, `cas:sha256-${string}`>> // chronolog-stark-vk/v1 refs
}

export interface GenesisValidatorSeed {
  readonly operatorKeyHex: string     // ML-DSA-65 pubkey (3904 hex chars)
  readonly consensusKeyHex: string    // ML-DSA-65 pubkey for Malachite votes
  readonly mempoolWrapKeyHex: string  // ML-KEM-768 wrap key for chronolog-encrypted-tx/v1 epoch DKG/shares
  readonly bondedStakeAtoms: string   // U256 locked in $assets validator bond vault
  readonly commissionBps: number      // 0..10000
  readonly maxCommissionBps: number   // Immutable upper bound
  readonly moniker: string
}
```

#### 1.2.1 `$admission` Constitutional Configuration (Zero Unilateral Admin)

Mainnet initializes `$admission` in `mode: 'paranoid'` with **no administrators, no host attestation key, and no host passes**:

```json
{
  "members": {},
  "admission": {
    "mode": "paranoid",
    "hostKey": null,
    "accounts": {},
    "grant": null,
    "agentGrant": null,
    "invites": {},
    "passes": null,
    "groupPolicy": null
  },
  "topicAccess": {
    "$reducers": { "requiredScope": "scope:gov-executor-only" },
    "$seals": { "requiredScope": "scope:gov-executor-only" },
    "$admission": { "requiredScope": "scope:none-frozen" },
    "$builders": { "allowPublicWrite": true },
    "$assets": { "allowPublicWrite": true },
    "$fees": { "allowPublicWrite": true },
    "$staking": { "allowPublicWrite": true },
    "$peers": { "allowPublicWrite": true },
    "$l2": { "allowPublicWrite": true },
    "$gov": { "allowPublicWrite": true },
    "ledger.native": { "allowPublicWrite": true },
    "ledger.bridge": { "allowPublicWrite": true },
    "ledger.shielded": { "allowPublicWrite": true }
  }
}
```

**Enforcement Rules:**
1. **`precheckOp` Gate (`UP-3`):** Before mempool admission or block inclusion, every replica runs the deterministic `precheckOp(op, state)` gate without mutating state:
   * Verifies `op.visibility === 'public'` (encrypted mempool envelopes `chronolog-encrypted-tx/v1` are decrypted into public ops at reveal before execution).
   * Verifies the ML-DSA-65 signature (`verifyMLDSA65Sync`, context `chronolog/ML-DSA-65/v1`).
   * Checks `op.nonce === expectedAuthorNonce(state, op.author)` (`ledger:invalid_nonce`).
   * Checks `op.gasLimit <= feePolicy.maxTxGas` (`ledger:gas_limit_exceeded`).
   * Checks the author's liquid native `Vault` balance in `$assets` covers `op.gasLimit * (currentBaseFee + op.priorityFeePerGas) + op.maxStorageDeposit` (`ledger:insufficient_fee`).
2. **No Direct Control-Plane Writes:** Because no actor holds `scope:gov-executor-only` or `scope:none-frozen` and `members` is empty (and `$admission.members` + `$admission.admission` are `'frozen'` in `$seals.paths`), no external key can mutate `$admission`, `$reducers`, or `$seals` directly. Only the constitutional `$gov` reducer can emit an atomic, timelocked, proof-carrying transition to `$reducers` or `$seals` inside the verified execution step.
3. **Public `$builders` Challenges:** Any ML-DSA-65 key paying gas may submit a refutation/challenge to `$builders` (for Optimistic L2 fraud proofs or disputed contract verification claims), ensuring permissionless fault reporting.

#### 1.2.2 `$reducers` Core Bindings (Lean 4 `CTIR` → `chronolog-wasm/v2`)

Every core ledger topic is bound to a `chronolog-wasm-manifest/v2` package compiled from Lean 4 `CTIR` (`chronolog-ctir/v1`), with `closedImports: true` (forbidding ambient import-map fallback) and attached build derivation (`chronolog-drv/v2`) + Lean proof certificate (`chronolog-proof-cert/v1`):

| Topic | Module / Contract Source | ABI & Profile | Declared Host Intrinsics | Responsibilities |
| :--- | :--- | :--- | :--- | :--- |
| `$assets` | `lean/ChronologLedger/Contracts/Assets.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset` | `chronolog-asset-def/v1` registry, native `CLG` asset, total supply invariants, `Vault`/`Bucket`/`Cap` kernel binding. |
| `$fees` | `lean/ChronologLedger/Contracts/Fees.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset` | `chronolog-fee-policy/v1`, EIP-1559 base fee update per settled batch, fee burn, validator tip distribution, storage-deposit escrow. |
| `$staking` | `lean/ChronologLedger/Contracts/Staking.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset`, `chronolog:merkle` | Validator bonds, delegations, unbonding queues, epoch validator snapshots for `UP-3`, slashing execution (`chronolog-ledger/slashing/v1`). |
| `$peers` | `lean/ChronologLedger/Contracts/Peers.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:merkle`, `chronolog:zk` | Mesh light-client registry tracking foreign logs' verified `ConsensusContract` epochs and finalized `stateRoot`/`partitionRoot` headers. |
| `$l2` | `lean/ChronologLedger/Contracts/L2.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:merkle`, `chronolog:zk`, `chronolog:asset` | Child L2 registrations, `chronolog-l2-anchor/v1`, `chronolog-da-cert/v1`, forced-inclusion queue, `$builders` optimistic challenge resolution, STARK validity settlement. |
| `$gov` | `lean/ChronologLedger/Contracts/Gov.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset`, `chronolog:merkle` | Stake-weighted timelocked proposal lifecycle, pre-vote proof verification gating, atomic sealed upgrades, fast-track non-constitutional quarantine. |
| `ledger.native` | `lean/ChronologLedger/Contracts/NativeTransfer.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset` | Native `CLG` transfers, batch transfers, deterministic `Vault` creation and delegation helpers. |
| `ledger.bridge` | `lean/ChronologLedger/Contracts/Bridge.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset`, `chronolog:merkle` | Cross-log `chronolog-bridge-packet/v1` lock/mint/burn/timeout routing backed by `$peers` and `chronolog-state-proof/v1`. |
| `ledger.shielded` | `lean/ChronologLedger/Contracts/ShieldedPool.lean` | `chronolog-wasm/v2` (`ledger-strict`) | `chronolog:math256`, `chronolog:asset`, `chronolog:merkle`, `chronolog:zk` | Private side-log ↔ Mainnet shielded pool (`chronolog-shielded-note/v1`), nullifier set (`chronolog-ledger/nullifier/v1`), PQ STARK conservation proofs. |

All core topic bindings additionally set:
* `fuel`: explicit deterministic `FuelPolicy` bounded by genesis `limits.maxFuel` (never `'trusted'`/`unmetered` on public L1).
* `forbidFloats: true`: enforced at load time (`wasm2:float_forbidden`).
* `closedImports: true`: isolates each topic's effective binding identity (`effectiveBindingIdentity()`).

#### 1.2.3 `$seals` & `$seals.specs` Constitutional Seals

Mainnet seals its verification law and immutable constitutional paths at genesis using Chronolog's `NormalizedSeals` schema (`packages/protocol/src/seals-schema.ts`):

```json
{
  "reducers": {
    "$admission": true,
    "$seals": true
  },
  "paths": {
    "$admission": {
      "members": "frozen",
      "admission": "frozen",
      "topicAccess.$admission": "frozen",
      "topicAccess.$reducers": "frozen",
      "topicAccess.$seals": "frozen"
    },
    "$assets": {
      "defs.<nativeAssetId>.decimals": "frozen",
      "defs.<nativeAssetId>.maxSupply": "frozen",
      "defs.<nativeAssetId>.originLogId": "frozen"
    },
    "$gov": {
      "constitution.minTimelockEpochs": "frozen",
      "constitution.minQuorumBps": "frozen",
      "constitution.vetoThresholdBps": "frozen",
      "constitution.forbidVaultSeizure": "frozen",
      "constitution.maxQuarantineEpochs": "frozen"
    },
    "$fees": {
      "policy.minBurnShareBps": "frozen"
    },
    "$seals": {
      "specs": "append-only"
    }
  },
  "specs": {
    "$assets": {
      "lean-constitutional": {
        "kind": "lean-cert",
        "specRef": "cas:sha256-<assets-contract-spec-hash>",
        "engineRef": "cas:sha256-<nanoda-lean4-wasm-descriptor-hash>",
        "buildEngineRef": "cas:sha256-<ctir-emitter-descriptor-hash>",
        "obligations": [
          "Chronolog.Verified.Assets.TotalTermination",
          "Chronolog.Verified.Assets.SupplyConservation",
          "Chronolog.Verified.Assets.NoUnconsumedBucket",
          "Chronolog.Verified.Assets.MaxSupplyCapRespected"
        ],
        "requireVerifiable": true,
        "governance": "sealed",
        "onRefuted": "freeze",
        "scope": {
          "exportName": "Assets",
          "contractHash": "sha256-<assets-contract-hash>",
          "translatorRef": "cas:sha256-<ctir-emitter-descriptor-hash>",
          "axioms": ["propext", "Classical.choice", "Quot.sound"]
        }
      }
    }
  }
}
```

The same `governance: 'sealed'`, `onRefuted: 'freeze'`, `requireVerifiable: true`, `nanoda-lean4.wasm` `engineRef`, and `["propext", "Classical.choice", "Quot.sound"]` axiom allowlist apply to **every** core topic (`$assets`, `$fees`, `$staking`, `$peers`, `$l2`, `$gov`, `ledger.native`, `ledger.bridge`, `ledger.shielded`), each pinning its own immutable constitutional theorem obligations:
* **`$fees`:** `TotalTermination`, `BaseFeeBounds`, `NoNegativeEscrow`, `FeeConservation`.
* **`$staking`:** `TotalTermination`, `StakeConservation`, `UnbondingExceedsSlashWindow`, `EquivocationSlashSound`.
* **`$peers`:** `TotalTermination`, `EpochMonotonicity`, `NoCrossLogImpersonation`.
* **`$l2`:** `TotalTermination`, `ChallengeWindowRespected`, `ForcedInclusionUnstoppable`, `DisputeResolutionSound`.
* **`$gov`:** `TotalTermination`, `TimelockEnforced`, `ProofGateBeforeVoting`, `CannotWeakenSeals`, `NoVaultSeizure`.
* **`ledger.native`, `ledger.bridge`, `ledger.shielded`:** `TotalTermination`, `LinearAssetConservation`, `NoUnconsumedBucket`, `NoDoubleSpendOrReplay`, `NullifierMonotonicity` (for `ledger.shielded`).

Because `governance: 'sealed'` and `onRefuted: 'freeze'` are set at genesis and `$seals.specs` is monotonically checked by `TopicKernel` (`checkSpecScopeMonotonicity`, `seal_cannot_weaken`), **not even a 100% stake governance vote can weaken a constitutional theorem, introduce custom axioms, or disable `nanoda-lean4.wasm` verification.**

#### 1.2.4 Initial `$staking`, `$fees`, and `chronolog-pos-consensus/v1` Parameters

| Subsystem | Parameter | Mainnet Genesis Default | Governance Mutable? |
| :--- | :--- | :--- | :--- |
| **Consensus (`chronolog-pos-consensus/v1`)** | `partition` | `'log'` (whole-log public BFT settlement) | Frozen (`'log'`) |
| | `epoch` | `0` (initial validator snapshot from `$staking`) | Auto-advances every `epochBlocks` |
| | `epochBlocks` | `14_400` blocks (~24 hours at 6s target block time) | Yes (bounded `[1_800, 100_800]`) |
| | `targetBlockTimeMs` | `6_000` ms | Yes (bounded `[2_000, 15_000]`) |
| | `quorumNumerator / Denominator` | `2 / 3` (strict `> 2/3` total bonded stake weight) | Frozen |
| | `maxValidators` | `128` active BFT validators per epoch | Yes (bounded `[32, 256]`) |
| | `encryptedMempool` | Enabled (`chronolog-encrypted-tx/v1`, threshold `> 2/3` epoch stake) | Yes (parameters only; cannot disable threshold binding) |
| **`$staking`** | `minValidatorSelfBond` | `50_000 CLG` (`50_000_000_000_000` atoms) | Yes (bounded) |
| | `unbondingEpochs` | `14` epochs (~14 days) | Yes (must remain `>= 2 * slashEvidenceWindowEpochs`) |
| | `slashEvidenceWindowEpochs` | `7` epochs (~7 days) | Yes (bounded `[3, 14]`) |
| | `equivocationSlashBps` | `1_000` (10% bonded stake burned + permanent tombstoning) | Yes (bounded `[500, 5_000]`) |
| | `downtimeSlashBps` | `50` (0.5% bonded stake burned + 2-epoch jail) | Yes (bounded `[10, 500]`) |
| **`$fees` (`chronolog-fee-policy/v1`)** | `targetBlockGas` | `15_000_000` fuel/gas units | Yes (bounded) |
| | `maxBlockGas` | `30_000_000` fuel/gas units | Yes (must satisfy `maxBlockGas == 2 * targetBlockGas`) |
| | `maxTxGas` | `5_000_000` fuel/gas units | Yes (bounded) |
| | `initialBaseFeeAtomsPerGas` | `100` atoms | Auto-adjusted by EIP-1559 |
| | `baseFeeMaxChangeDenominator` | `8` (±12.5% max base-fee change per block) | Yes (bounded `[4, 32]`) |
| | `baseFeeBurnShareBps` | `8_000` (80% burned, 20% to epoch staking reward pool) | Yes (`>= minBurnShareBps = 5_000` frozen) |
| | `storageDepositAtomsPerByte` | `10_000` atoms/byte (refunded on deletion) | Yes (bounded) |
| **`$l2` Defaults** | `minOptimisticChallengeEpochs` | `7` epochs (~7 days) | Yes (bounded `[3, 14]`) |
| | `maxForcedInclusionDelayBlocks` | `1_200` blocks (~2 hours) | Yes (bounded `[100, 7_200]`) |

#### 1.2.5 Genesis Consensus Contract (`chronolog-consensus-contract/v1`)

Genesis embeds the epoch-0 `ConsensusContract` pointing to the pinned `chronolog-pos-consensus/v1` Malachite verifier module:

```json
{
  "format": "chronolog-consensus-contract/v1",
  "epoch": 0,
  "partition": "log",
  "verifier": {
    "module": "cas:sha256-<pos-verifier-wasm-pkg-hash>",
    "export": "verifyPosSettlement"
  },
  "config": {
    "format": "chronolog-pos-consensus/v1",
    "epoch": 0,
    "epochBlocks": 14400,
    "quorumThresholdBps": 6667,
    "stakingTopic": "$staking",
    "encryptedMempool": {
      "enabled": true,
      "envelopeFormat": "chronolog-encrypted-tx/v1",
      "revealTimeoutMs": 3000
    },
    "validators": [
      {
        "operatorKey": "<3904-hex-ml-dsa-65>",
        "consensusKey": "<3904-hex-ml-dsa-65>",
        "mempoolWrapKey": "<2368-hex-ml-kem-768>",
        "votingPower": "50000000000000"
      }
    ]
  }
}
```

### 1.3 Deterministic Genesis Ceremony

Mainnet genesis is assembled offline and reproducibly:
1. Each genesis validator publishes a signed `GenesisValidatorSeed` JSON record (signed under its ML-DSA-65 `operatorKey` over `chronolog/ML-DSA-65/v1`).
2. `chronolog-ledger genesis assemble --params mainnet-params.json --validators ./validators/*.json` compiles all Lean 4 `CTIR` contracts reproducibly, runs `nanoda-lean4.wasm` on every `chronolog-proof-cert/v1`, builds the canonical `LogGenesis` CBOR bytes, and outputs `{ logId, genesisHash, casNodesBundleHash }`.
3. Every validator independently runs the exact command and verifies identical `logId` before starting Malachite height 1.

---

## 2. Constitutional On-Log Governance (`$gov`)

`$gov` replaces ad-hoc admin keys with a deterministic, stake-weighted, timelocked, proof-carrying state machine implemented in Lean 4 `CTIR` (`$gov` public control topic).

### 2.1 Proposal Taxonomy & Constitutional Boundaries

| Proposal Kind | Allowed Target | Constitutional Constraints |
| :--- | :--- | :--- |
| `'parameter_change'` | Non-frozen paths in `$fees`, `$staking`, `$l2`, `$peers`, `$gov` | Rejected if any target path is `'frozen'` in `$seals.paths` or violates hard numeric invariants proven in the target topic's reducer. |
| `'contract_upgrade'` | `$reducers` binding update for a core topic, or registering/deprecating a `chronolog-stark-vk/v1` in `$l2` / `ledger.shielded` | MUST attach reproducible `chronolog-drv/v2` + `chronolog-proof-cert/v1` passing `nanoda-lean4.wasm` against `$seals.specs` **before voting opens**, plus verified `planReducerSync` / `dryRunReducerUpgrade` artifact. |
| `'spec_ratchet'` | Monotonic tightening of `$seals.specs` (new obligations, stricter bounds) or adding `'frozen'`/`'append-only'` paths in `$seals.paths` | Strictly monotonic (`checkSpecScopeMonotonicity`); weakening is kernel-rejected (`seal_cannot_weaken`). |
| `'emergency_quarantine'` | Time-bounded pause/rate-limit on a specific `$l2` withdrawal channel, `$peers` bridge route, or non-constitutional application module | Fast-track supermajority (Section 2.4). Cannot touch user `Vault`s, cannot mint/burn assets, cannot alter `$admission` or `$seals`, and auto-expires after `maxQuarantineEpochs`. |

### 2.2 Proposal Lifecycle State Machine

```mermaid
stateDiagram-v2
    [*] --> draft: submitDraft()
    draft --> deposit: lockDeposit(Bucket)
    draft --> expired: draftTtlElapsed
    deposit --> voting: preVoteGatePasses()
    deposit --> expired: depositWindowElapsed [refund]
    voting --> rejected: quorumMissed || yesBelowThreshold
    voting --> vetoed: noWithVeto >= vetoThreshold [burnDeposit]
    voting --> timelock: quorumMet && yesPassed [refundDeposit]
    timelock --> vetoed: buildersRefutationUpheld
    timelock --> queued: timelockElapsed && noActiveRefutation
    queued --> executed: executeProposal() [atomic]
    queued --> expired: executionGraceElapsed
```

#### Exact Transition Rules & Parameters

| State | Entry Requirement | Timing / Threshold (Mainnet Defaults) | Economic & Safety Semantics |
| :--- | :--- | :--- | :--- |
| **`draft`** | Author pays ordinary tx gas and submits canonical proposal payload + CAS refs (`derivationRef`, `proofCertRef`, `migrationPlanRef` if `contract_upgrade`). | Max `2` epochs to reach min deposit, else `expired`. | Zero stake required to draft; enables public review and off-log dry-running. |
| **`deposit`** | Anyone (proposer or community) contributes linear `Bucket`s of native `CLG` into the proposal's `$assets` escrow `Vault` until `totalDeposit >= minDeposit` (`5_000 CLG`). | Deposit window: `3` epochs. | Deposit is held in a kernel-owned linear `Vault` (zero risk of loss or double-credit). |
| **`voting`** | Automatic transition when `totalDeposit >= minDeposit` **AND** the **Pre-Vote Admission Gate** (Section 2.3) passes. | Voting period: `7` epochs (`100_800` blocks). Snapshot taken at `snapshotEpoch = currentEpoch` in `$staking`. | Voting power equals bonded + delegated stake at `snapshotEpoch` (delegators may override their validator's vote before voting closes). |
| **`timelock`** | Voting closed with `participation >= 33.34%` (`minQuorumBps = 3334`), `yes / (yes + no + no_with_veto) >= 66.67%` (`passThresholdBps = 6667` for upgrades; `5001` for parameter changes), and `no_with_veto / participating < 33.34%` (`vetoThresholdBps = 3334`). | Timelock: `7` epochs (`minTimelockEpochs = 7` frozen) for `contract_upgrade` & `spec_ratchet`; `3` epochs for `parameter_change`. | Deposit returned to contributors on pass/normal rejection. Deposit **burned** if `vetoed` (`no_with_veto >= 33.34%`). Gives node operators time to audit, challenge in `$builders`, or exit. |
| **`queued`** | `currentEpoch >= timelockEndEpoch` AND zero upheld or open-from-refuted `$builders` challenges against the proposal's `(drvRef, outputRef)`. | Execution grace window: `3` epochs. | Permissionless execution: any account may trigger `executeProposal(proposalId)` and collect a small execution gas rebate. |
| **`executed`** | Atomic execution of payload inside `$gov` reducer step. | Single settled block. | Re-checks `$seals.specs` & `$seals.paths` in-loop inside `TopicKernel`; if any precondition fails, rolls back atomically. |
| **`vetoed`** | Either `no_with_veto >= vetoThresholdBps` during `voting`, OR an upheld `$builders` refutation during `timelock`. | Terminal. | On `no_with_veto` or disproved build/proof claim, escrowed deposit is burned to prevent spam/malicious proposals. |

### 2.3 Proof-Carrying Upgrade Pipeline

Upgrading any sealed core contract (`$assets`, `$fees`, `$staking`, `$peers`, `$l2`, `$gov`, `ledger.native`, `ledger.bridge`, `ledger.shielded`) follows a strict, deterministic six-stage pipeline:

1. **Contract & Proof Authoring (Off-Log):**
   * Modify the Lean 4 `CTIR` contract (or `no_std` Rust + `Charon`/`Aeneas` contract) while preserving all existing constitutional theorem signatures in `Chronolog.Verified.<ExportName>.*`.
   * Run `chronolog-ledger build --reproducible` to emit:
     * `chronolog-ctir/v1` (or verified Rust source tree CAS ref),
     * `chronolog-wasm-manifest/v2` (`ledger-strict`, `forbidFloats: true`, `closedImports: true`),
     * `chronolog-abi/v1` schema diff,
     * `chronolog-drv/v2` build derivation referencing the pinned `buildEngineRef`.
   * Run `chronolog-ledger prove --nanoda` to emit `chronolog-proof-cert/v1` and verify it locally inside fuel-metered `nanoda-lean4.wasm` (`chronolog-verify-result/v1` with `verdict: 'proved'`).
2. **Dry-Run & Migration Planning (Off-Log, Reproducible):**
   * Run Chronolog's `planReducerSync({ current: $reducers, seals: $seals, ...newBundle })` and `dryRunReducerUpgrade({ specifier, source/package })` against a live fork/snapshot of Mainnet state.
   * Verify `plan.blockedBySeals` is empty for the target topic. If state schema evolves, include an explicit, total, proof-carrying migration step whose conservation theorem is part of `chronolog-proof-cert/v1` (never silent row reinterpretation).
3. **Pre-Vote Admission Gate (On-Log, Inside `$gov`):**
   * Before transitioning `deposit` → `voting`, `$gov` deterministically verifies all five conditions (rejecting with `seal:spec_claim_refuted`, `seal:spec_scope_unmet`, `wasm2:float_forbidden`, or `ledger:capability_denied` on failure):
     1. `binding.derivation` (`chronolog-drv/v2`) matches `$seals.specs[topic].buildEngineRef` and commits to the exact proposed `chronolog-wasm-manifest/v2` bytecode hash.
     2. The WASM module passes `chronolog-wasm/v2` `'ledger-strict'` validation (no floats, declared host intrinsics only, bounded memory/table/stack, `closedImports: true`).
     3. The attached `chronolog-proof-cert/v1` verifies cleanly under the pinned `nanoda-lean4.wasm` `engineRef` (`chronolog-verify-result/v1.verdict === 'proved'`), satisfies every obligation in `$seals.specs[topic].obligations`, binds the exact `contractHash` and `bodyHash`, and uses only allowlisted axioms (`["propext", "Classical.choice", "Quot.sound"]`).
     4. Neither `(buildDrvRef, moduleRef)` nor `(verifyDrvRef, verifyResultRef)` has an active or upheld refutation in `$builders`.
     5. No target path mutation in the migration plan violates `$seals.paths`.
4. **Stake-Weighted Voting (`voting`):** Stakers evaluate the human-readable `chronolog-abi/v1` diff, migration dry-run report, and economic impact, knowing formal safety invariants are already machine-checked.
5. **Timelock & `$builders` Challenge Window (`timelock`):** Independent verifiers re-execute the `chronolog-drv/v2` build derivation and `nanoda-lean4.wasm` proof derivation. If a verifier proves a build/proof mismatch via `$builders`, the proposal is automatically moved to `vetoed` (`seal:spec_claim_refuted`).
6. **Atomic Execution (`queued` → `executed`):** `$gov` applies the `planReducerSync` `$reducers` update atomically. Because all replicas execute under `append-only` BFT settlement order, every node switches to the new `chronolog-wasm/v2` bytecode at the exact same settled height with zero fork risk.

### 2.4 Emergency Security Pause & Quarantine (Zero God-Mode Admin)

Mainnet provides rapid incident containment without introducing any centralized pause key:

1. **Automatic Refutation Freeze (0-block governance latency):**
   * Because every core topic has `onRefuted: 'freeze'` in `$seals.specs`, any verifier who proves a violation or disproves a claimed verification derivation in `$builders` immediately causes `TopicKernel` to freeze writes to the affected topic (`verification_refuted`).
   * Unfreezing requires either overturning a non-sealed dispute (impossible for `governance: 'sealed'` unless the pinned verifier check passes) or enacting a proof-carrying `contract_upgrade` via `$gov`.
2. **Fast-Track Supermajority Quarantine (`emergency_quarantine`):**
   * **Scope (strictly bounded):** May ONLY pause outbound withdrawals on a specific `$l2` child channel, pause inbound minting on a specific `$peers` bridge route (`ledger.bridge`), or rate-limit a non-constitutional application topic. It **cannot** freeze `$gov`, `$staking`, `$builders`, or `$l2` forced-inclusion queues, and **cannot** transfer, burn, or seize any user `Vault`.
   * **Threshold & Timing:** Requires `deposit = 25_000 CLG` (5× normal), voting window = `1` epoch (24h, with **instant early close** once `yes >= 75%` of total bonded stake and `no_with_veto < 10%`), and `timelock = 0`.
   * **Auto-Expiry:** Expires automatically after `maxQuarantineEpochs = 7` epochs (frozen in `$gov.constitution.maxQuarantineEpochs`) unless resolved by a full proof-carrying upgrade or renewed by another `>= 75%` vote.
3. **L2 Escape-Hatch Immunity:**
   * Even if an L2 sequencer halts or its optimistic withdrawal bridge is quarantined, users can always submit transactions to the L1 `$l2` forced-inclusion queue or execute a `'zk-final'` state-proof exit directly against verified L2 DA commitments.

---

## 3. Full-Stack Integrated Developer Experience

A core thesis of `chronolog-ledger` is that developers should not maintain separate stacks for collaborative local-first UX, application databases, and formally verified financial contracts. One monorepo project compiles and deploys across all three tiers of the Code Rigor axis while sharing one `chronolog-abi/v1` schema and one reactive `FinalityTier` UI model.

### 3.1 Unified Application Template Anatomy

```text
my-dao-workspace/
├── chronolog.template.json          # Multi-log template manifest (pins reducers, topics, partitions, seals)
├── chronolog.lock.json              # Deterministic CAS hashes + verifyDrvRef / verifyResultRef lockfile
├── package.json                     # pnpm workspace scripts
├── contracts/
│   └── core/
│       ├── lakefile.lean            # Lean 4 CTIR constitutional/escrow contracts
│       ├── EscrowVault.lean         # Total CTIR contract -> chronolog-wasm/v2 + chronolog-proof-cert/v1
│       ├── Cargo.toml               # Optional no_std Rust contract + Charon/Aeneas harness
│       └── src/
│           └── treasury.rs          # Safe no_std Rust using chronolog-contract-sdk (Vault/Bucket/Cap)
├── circuits/                        # Optional PQ STARK circuits (clean / Plonky3+WHIR)
│   └── PrivateVote.lean             # Verified circuit -> chronolog-stark-vk/v1
├── reducers/
│   └── app/
│       ├── workspace-notes.ts       # QuickJS-NG eventual collaborative CRDT topic (notes, proposals draft)
│       ├── analytics-sql.ts         # SQLite-CAS + chronolog/rls read/write projections
│       └── effects-bridge.ts        # Consumes settled partition events via createSessionEffects
├── schemas/                         # Generated by `chronolog-ledger build` (checked into git)
│   ├── escrow-vault.abi.json        # Canonical chronolog-abi/v1
│   ├── treasury.abi.json            # Canonical chronolog-abi/v1
│   └── generated-hooks.ts           # Typed TypeScript command builders + React live-view hooks
└── ui/
    ├── src/
    │   ├── App.tsx                  # React app combining eventual drafts + settled treasury + bridge
    │   ├── FinalityBadge.tsx        # Renders UP-4 6-level FinalityTier badges
    │   └── views/
    │       └── EscrowDashboard.tsx  # Uses createLiveView + generated-hooks.ts
    └── vite.config.ts
```

### 3.2 Bridging the Intra-Log Eventual ↔ Consensus Seam in Application Code

Per `00-ARCHITECTURE.md` §2.1, Chronolog enforces strict write isolation (`settlement:cross_partition_write`) between open eventual topics and settled ledger partitions. The full-stack SDK makes this seam ergonomic and type-safe:

```ts
// ui/src/views/EscrowDashboard.tsx
import { useLiveView, useContractCommand, FinalityBadge } from '@chronolog-ledger/react'
import { EscrowVaultAbi } from '../../schemas/generated-hooks.js'
import type { FinalityTier } from '@chronolog/peer-session'

const SETTLED_TIERS: ReadonlySet<FinalityTier> = new Set(['bft-prefix', 'hub-optimistic', 'zk-final'])

export function EscrowDashboard({ session, profileId, escrowId }: Props) {
  // 1. Collaborative draft (eventual CRDT topic, instant local-first edits + IndexedDB stale paint)
  const draft = useLiveView(
    session,
    async (view) => view.topic('workspace.notes'),
    { watchTopics: ['workspace.notes'], persistKey: `draft:${escrowId}`, profileId },
  )

  // 2. Authoritative Escrow Vault (settled partition; typed via chronolog-abi/v1)
  const escrow = useLiveView(
    session,
    async (view) => view.query('ledger.escrow', EscrowVaultAbi.queries.getEscrow({ escrowId })),
    { watchTopics: ['ledger.escrow'], persistKey: `escrow:${escrowId}`, profileId },
  )

  // 3. Typed command builder: constructs a dedicated settled-partition command with linear Bucket intent
  const releaseEscrow = useContractCommand(session, 'ledger.escrow', EscrowVaultAbi.commands.release, {
    targetPartition: { kind: 'topics', topics: ['ledger.escrow'] },
    encryptMempool: true, // Wraps into chronolog-encrypted-tx/v1 when targeting PoS Mainnet
  })

  // UP-4 surfaces exact FinalityTier on every ReadView revision
  const escrowTier: FinalityTier = escrow.snapshot?.revision.finalityTier ?? 'provisional'
  const canShipGoods = SETTLED_TIERS.has(escrowTier) && escrow.snapshot?.value.status === 'funded'

  return (
    <section>
      <header>
        <h2>{draft.snapshot?.value.title ?? 'Loading draft…'}</h2>
        <FinalityBadge tier={draft.snapshot?.revision.finalityTier ?? 'provisional'} />
      </header>

      <div className="escrow-card">
        <span>Escrow Balance: {escrow.snapshot?.value.amountAtoms ?? '0'}</span>
        {/* Live progression: provisional -> local-eventual -> tsa-soft -> bft-prefix -> hub-optimistic -> zk-final */}
        <FinalityBadge tier={escrowTier} />
        <button
          disabled={!canShipGoods || releaseEscrow.pending}
          onClick={() => releaseEscrow.submit({ escrowId })}
        >
          Release Funds
        </button>
      </div>
    </section>
  )
}
```

#### Frontend UX Rules for `FinalityTier` Progression

| `FinalityTier` | UI Badge & Interaction Contract | Permitted Side Effects |
| :--- | :--- | :--- |
| `'provisional'` | Dimmed skeleton/preview indicator (`stale` or unreplayed candidate). | Read-only display preview. Buttons that act on authoritative balances stay disabled. Never persisted to `chronolog-views:<profileId>` (already enforced by `createLiveView`). |
| `'local-eventual'` | "Saved locally / syncing" (blue). Instant optimistic editing on collaborative topics. | Local collaborative edits, offline authoring, drafting intents. Never authoritative money settlement. |
| `'tsa-soft'` | "Soft-confirmed by sequencer" (teal, ~100–500ms). | Optimistic L2 UX feedback, immediate game/app state progression. |
| `'bft-prefix'` | "Settled (BFT)" (green). | Authoritative intra-log settlement, `createSessionEffects` webhooks, escrow release, invoicing. |
| `'hub-optimistic'` | "Hub-final (challenge elapsed)" (emerald). | Cross-log optimistic L2 → Mainnet withdrawal claim. |
| `'zk-final'` | "ZK-final (PQ STARK)" (violet/verified shield). | Instant L2 → Mainnet finality, shielded side-log mint/burn settlement, light-client proof export. |

### 3.3 Unified CLI Workflow (`chronolog-ledger`)

The `@chronolog-ledger/cli` binary provides a single cohesive workflow across Lean 4, Rust, QuickJS, STARK circuits, and mesh operations:

| Command | Behavior & Exact Outputs |
| :--- | :--- |
| `chronolog-ledger init <dir> [--template fullstack\|contract-lean\|contract-rust\|l2-rollup\|private-side-log]` | Scaffolds a workspace from `templates/`, initializes `chronolog.template.json`, pins toolchain versions, and generates a local ML-DSA-65 + ML-KEM-768 developer identity. |
| `chronolog-ledger build [--profile ledger-strict] [--reproducible]` | 1. Compiles Lean 4 `CTIR` (`chronolog-ctir/v1`) and/or `no_std` Rust (`wasm32-unknown-unknown`) contracts.<br>2. Validates every module against `chronolog-wasm/v2` (`forbidFloats: true`, host-intrinsic allowlist, static bounds) and emits `chronolog-wasm-manifest/v2`.<br>3. Packs QuickJS-NG app reducers via `packReducers()` (`chronolog-pkg/v1`).<br>4. Emits canonical `chronolog-abi/v1` files + typed TypeScript/React hooks (`schemas/generated-hooks.ts`) and `chronolog-drv/v2` reproducible build descriptors into `chronolog.lock.json`. |
| `chronolog-ledger prove [--nanoda] [--aeneas] [--zk]` | 1. For Lean `CTIR`: exports `.export` and produces `chronolog-proof-cert/v1`.<br>2. For Rust contracts (`--aeneas`): runs `Charon` → `Aeneas` → Lean 4 proof check → `chronolog-proof-cert/v1`.<br>3. Runs fuel-metered `nanoda-lean4.wasm` (`wasi-cas-v1`) on every `chronolog-proof-cert/v1` and writes `chronolog-verify-result/v1` into `chronolog.lock.json`.<br>4. With `--zk`: compiles `clean` circuits, emits `chronolog-stark-vk/v1`, and runs a self-test proof through `chronolog:zk`. |
| `chronolog-ledger test [--layer 1\|2\|3\|4\|all] [--mutations]` | Runs the project's unit, property (`chronolog-prop-qjs`), differential `CTIR`-vs-WASM, TLA+ (`tla-ts`), and Lean verification tests; `--mutations` runs project mutation checks. |
| `chronolog-ledger devnet <up\|down\|status\|logs\|fault>` | Launches and controls the local 3-log mesh devnet (Section 3.4). |
| `chronolog-ledger deploy --target <devnet\|testnet\|mainnet\|logId> [--propose-gov]` | 1. Runs `planReducerSync` + `dryRunReducerUpgrade` against target log's current `$reducers` and `$seals`.<br>2. Uploads missing CAS nodes (`chronolog-wasm-manifest/v2`, `chronolog-drv/v2`, `chronolog-proof-cert/v1`).<br>3. Signs `kind: 'verify'` claims (`chronolog-attestation/v1`) for non-sealed apps, OR submits a `$gov` `contract_upgrade` proposal (`--propose-gov`) for constitutional logs. |
| `chronolog-ledger bridge <register-peer\|send\|prove-state\|force-include\|exit-shielded>` | Operational & testing commands for cross-log mesh workflows: registers foreign `ConsensusContract` epochs into `$peers`, generates/verifies `chronolog-state-proof/v1`, sends `chronolog-bridge-packet/v1`, submits L1 `$l2` forced inclusions, or generates a `chronolog-shielded-note/v1` + `chronolog-stark-proof/v1` private exit. |

### 3.4 Local Multi-Log Mesh Devnet (`chronolog-ledger devnet up`)

Developers test full mesh, L2, and privacy flows locally on one laptop without external infrastructure. `chronolog-ledger devnet up` boots a deterministic, isolated 3-log mesh topology in under 15 seconds:

```mermaid
flowchart LR
    subgraph L1["Log 1: Local Mainnet L1 (Zero-Trust Public PoS)"]
        V1["Validator 1 (Malachite)"]
        V2["Validator 2 (Malachite)"]
        V3["Validator 3 (Malachite)"]
        V4["Validator 4 (Malachite)"]
    end

    subgraph L2["Log 2: App L2 Sublog (Mixed Consensus)"]
        SEQ["TSA Soft-Sequencer"]
        WATCH["Optimistic Watcher ($builders)"]
        PROVER["PQ STARK Prover (Plonky3+WHIR)"]
    end

    subgraph PRIV["Log 3: Private Encrypted Side Log"]
        ALICE["Alice Local Replica (ML-KEM-768)"]
        BLIND["Blind Host Relay (Control Only)"]
    end

    RELAY["Local Mesh Relayer & Explorer UI"]

    L2 -- "chronolog-l2-anchor/v1 + chronolog-da-cert/v1" --> L1
    L1 -- "Forced Inclusion Queue ($l2)" --> L2
    L1 <-->|"chronolog-bridge-packet/v1 + chronolog-state-proof/v1"| RELAY
    L2 <-->|"chronolog-bridge-packet/v1 + chronolog-state-proof/v1"| RELAY
    PRIV -- "chronolog-shielded-note/v1 + chronolog-stark-proof/v1" --> L1
```

#### Devnet Components & Shortened Timings

1. **Log 1 — Local Mainnet L1 (`http://127.0.0.1:4101..4104`):**
   * 4 stake-weighted Malachite PoS validators (`chronolog-pos-consensus/v1`), 1s block time, `epochBlocks = 30`, `checkpoints.trust = 'none'`, `chronolog-encrypted-tx/v1` enabled.
   * Full constitutional genesis (`$assets`, `$fees`, `$staking`, `$peers`, `$l2`, `$gov`, `ledger.native`, `ledger.bridge`, `ledger.shielded`) with `nanoda-lean4.wasm` `$seals.specs` active.
2. **Log 2 — Mixed-Consensus L2 Sublog (`http://127.0.0.1:4201`):**
   * 1 TSA sequencer (`chronolog-tsa-consensus/v1`, 200ms soft batches) + 1 independent Optimistic Watcher + optional PQ STARK prover worker.
   * Mixes an open collaborative topic (`workspace.notes`, `'local-eventual'`) with a settled ledger partition (`ledger.escrow`, `'tsa-soft'` → `'hub-optimistic'` / `'zk-final'`).
   * Anchored to Log 1 `$l2` with devnet challenge window `Δ = 15` L1 blocks and forced-inclusion SLA = `10` L1 blocks.
3. **Log 3 — Private Encrypted Personal/Org Side Log (`http://127.0.0.1:4301`):**
   * `privateLog: true` with `chronolog/groups` (ML-KEM-768 + Key-Tagged TreeKEM), paired with a blind host relay (`blindHostMode: true`) that cannot read private payloads.
   * Demonstrates private shielded transfers and `chronolog-shielded-note/v1` + `chronolog-stark-proof/v1` exit/entry against Log 1 `ledger.shielded`.
4. **Built-in Fault Injection Suite (`chronolog-ledger devnet fault <scenario>`):**
   * `validator-equivocate --node v4` — Injects a double-sign at height `h`; asserts `chronolog-ledger/slashing/v1` evidence is submitted, `v4` is slashed 10% and tombstoned in `$staking`, while `v1..v3` continue settling blocks cleanly.
   * `tsa-censor --op <opId>` — Instructs the L2 TSA sequencer to drop `<opId>`; submits `<opId>` to L1 `$l2` forced-inclusion queue; asserts either deterministic L2 inclusion within 10 L1 blocks or `consensus:forced_inclusion_missed` sequencer slashing and permissionless escape.
   * `l2-fraud-anchor` — Forces L2 sequencer to post a forged `chronolog-l2-anchor/v1` state root to L1 `$l2`; asserts Watcher detects mismatch, files a `$builders` one-step fraud proof, slashes sequencer bond, and rolls back the pending anchor before `Δ` closes.
   * `net-partition --groups v1,v2:v3,v4 --duration 15s` — Splits L1 50/50 (no ≥2/3 quorum), verifies zero conflicting commits (safety), heals partition, verifies immediate liveness resumption.
   * `private-blind-audit` — Dumps all bytes stored on Log 3's blind host and verifies zero leakage of private note values, recipients, or shielded exit linkability.

---

## 4. Repository Layout, Package Graph & Parallel Implementation Execution Plan

### 4.1 Exact Workspace Layout (`/home/werg/chronolog-ledger`)

```text
/home/werg/chronolog-ledger/
├── package.json                        # Root pnpm scripts (verify:all, test:strict, test:mutations, ...)
├── pnpm-workspace.yaml                 # packages/*, templates/*
├── tsconfig.base.json                  # Strict ESM TypeScript config
├── Cargo.toml                          # Rust workspace root (crates/*)
├── rust-toolchain.toml                 # Pinned Rust + wasm32-unknown-unknown + wasm32-wasip1
├── lean-toolchain                      # Pinned Lean 4 toolchain (aligned with nanoda-lean4.wasm)
├── lakefile.lean                       # Lean 4 workspace root (lean/*)
├── docs/
│   └── specs/
│       ├── 00-ARCHITECTURE.md
│       ├── 01-TOTAL-CONTRACTS.md
│       ├── 02-LEDGER-VM.md
│       ├── 03-CONSENSUS-AND-CENSORSHIP.md
│       ├── 04-MESH-L2-BRIDGES.md
│       ├── 05-PQ-ZK-LAYER.md
│       └── 06-MAINNET-AND-DX.md
├── packages/                           # TypeScript packages (Tier-1 unless marked Tier-2)
│   ├── types/                          # @chronolog-ledger/types (Tier-1: 15 CAS codecs, 8 domains, errors)
│   ├── abi/                            # @chronolog-ledger/abi (Tier-1: chronolog-abi/v1 validator + TS codegen)
│   ├── wasm-vm/                        # @chronolog-ledger/wasm-vm (Tier-1: chronolog-wasm/v2 host & WASM validator wrapper)
│   ├── asset-kernel/                   # @chronolog-ledger/asset-kernel (Tier-1: Vault/Bucket/Cap + $assets)
│   ├── fees/                           # @chronolog-ledger/fees (Tier-1: EIP-1559 $fees + precheckOp + storage rent)
│   ├── consensus/                      # @chronolog-ledger/consensus (Tier-1 verifier + TSA/PoS/FOCIL/encrypted mempool)
│   ├── mesh/                           # @chronolog-ledger/mesh (Tier-1: $peers, state proofs, bridges, $l2, dispute game)
│   ├── zk/                             # @chronolog-ledger/zk (Tier-1: chronolog:zk WASM verifier + shielded note codec)
│   ├── gov/                            # @chronolog-ledger/gov (Tier-1: $gov proposal lifecycle + proof-carrying upgrades)
│   ├── mainnet/                        # @chronolog-ledger/mainnet (Tier-1: chronolog-mainnet-v1 genesis & artifacts)
│   ├── react/                          # @chronolog-ledger/react (Tier-1 Browser: createLiveView + FinalityTier hooks)
│   ├── verify/                         # @chronolog-ledger/verify (Tier-1/2: DST cluster, differential oracles, TLA+/Lean runners)
│   ├── devnet/                         # @chronolog-ledger/devnet (Tier-2 Node: 3-log local mesh + fault injector)
│   └── cli/                            # @chronolog-ledger/cli (Tier-2 Node: `chronolog-ledger` CLI)
├── crates/                             # Rust Cargo workspace
│   ├── chronolog-wasm2-validator/      # wasm32-compiled validator (forbidFloats, bounds, intrinsics -> Tier-1 WASM)
│   ├── chronolog-contract-sdk/         # no_std safe Rust SDK (Vault/Bucket/Cap, Charon/Aeneas-friendly)
│   ├── chronolog-tsa-sequencer/        # TSA soft-sequencer host + equivocation detector
│   ├── chronolog-malachite-pos/        # Stake-weighted Malachite PoS BFT engine + FOCIL + threshold mempool
│   ├── chronolog-stateright-pos/       # Real Stateright model checker over chronolog-malachite-pos
│   ├── chronolog-stark-verifier-wasm/  # Pure wasm32 Plonky3+WHIR verifier (Tier-1 `chronolog:zk`, deterministic)
│   └── chronolog-stark-prover/         # Native multi-threaded Plonky3+WHIR prover (Tier-2 Node/CLI/prover worker)
├── lean/                               # Lean 4 Lake workspace
│   ├── ChronologLedger/
│   │   ├── CTIR/                       # Total eDSL syntax, semantics, bounds, verified WASM emitter
│   │   ├── Contracts/                  # Constitutional Mainnet contracts (Assets, Fees, Staking, Peers, L2, Gov, Bridge, Shielded)
│   │   ├── Aeneas/                     # Proof harnesses for Charon/Aeneas-translated Rust contracts
│   │   ├── Circuits/                   # `clean`/zkLean verified PQ STARK circuits
│   │   └── MainnetProofs.lean          # Top-level constitutional invariant theorems
│   └── exports/                        # Byte-pinned `.export` artifacts checked by nanoda-lean4.wasm
├── specs/
│   ├── tla/                            # Layer-1 TLA+ models + .cfg files (checked via tla-ts)
│   └── crypto/                         # Layer-2 Tamarin (.spthy) & ProVerif (.pv) models
├── templates/                          # Scaffolded by `chronolog-ledger init`
│   ├── fullstack-dao/
│   ├── contract-lean/
│   ├── contract-rust/
│   ├── l2-rollup/
│   └── private-side-log/
└── tools/                              # CI, verification & mutation infrastructure
    ├── verify-changes.mjs
    ├── verify-formal.mjs
    ├── test-mutations.mjs
    ├── test-determinism.mjs
    └── mutations/                      # JSON mutation manifests per subsystem
```

### 4.2 Package Dependency Graph & Tier-1/Tier-2 Boundary

Every package on the verification/execution path is **Tier-1** (pure TypeScript + reproducible `wasm32`, zero host-native code, identical across Node, browsers, and Cloudflare `workerd`). Native provers, Stateright, CLI, and devnet live strictly in **Tier-2**.

```mermaid
flowchart TD
    UP["Upstream @chronolog/* (with UP-1..UP-4)"]

    subgraph T1["Tier-1 Core (Node + Browser + workerd — Zero Host-Native)"]
        TYPES["@chronolog-ledger/types"]
        ABI["@chronolog-ledger/abi"]
        WASM2["@chronolog-ledger/wasm-vm (+ wasm2-validator.wasm)"]
        ASSETS["@chronolog-ledger/asset-kernel"]
        FEES["@chronolog-ledger/fees"]
        CONS["@chronolog-ledger/consensus"]
        ZK["@chronolog-ledger/zk (+ stark-verifier.wasm)"]
        MESH["@chronolog-ledger/mesh"]
        GOV["@chronolog-ledger/gov"]
        MAINNET["@chronolog-ledger/mainnet"]
        REACT["@chronolog-ledger/react"]
    end

    subgraph T2["Tier-2 Native / Tooling (Node + Rust + Lean)"]
        LEAN["lean/ CTIR + Contracts + clean Circuits"]
        RSDK["crates/chronolog-contract-sdk (+ Charon/Aeneas)"]
        POS["crates/chronolog-malachite-pos + tsa-sequencer"]
        PROVER["crates/chronolog-stark-prover"]
        DEVNET["@chronolog-ledger/devnet"]
        CLI["@chronolog-ledger/cli"]
        VERIFY["@chronolog-ledger/verify (+ stateright-pos)"]
    end

    UP --> TYPES
    TYPES --> ABI
    TYPES --> WASM2
    WASM2 --> ASSETS
    ASSETS --> FEES
    TYPES --> ZK
    FEES --> CONS
    ASSETS --> CONS
    CONS --> MESH
    ZK --> MESH
    ASSETS --> MESH
    CONS --> GOV
    MESH --> GOV
    FEES --> GOV
    GOV --> MAINNET
    ABI --> REACT
    UP --> REACT

    LEAN -. "emits wasm/v2 + proof-cert/v1" .-> MAINNET
    RSDK -. "emits wasm/v2 + abi/v1" .-> ABI
    POS --> DEVNET
    PROVER --> DEVNET
    MAINNET --> DEVNET
    DEVNET --> CLI
    ABI --> CLI
    MAINNET --> VERIFY
    POS --> VERIFY
    PROVER --> VERIFY
```

### 4.3 Parallel Implementation Dependency DAG (Wave 0 → Wave 1 → Wave 2)

Implementation is structured into **three waves** so up to 5 independent engineering tracks (or parallel agent worktrees) execute simultaneously in Wave 1 with zero merge conflicts:

```mermaid
flowchart LR
    subgraph W0["Wave 0: Substrate & Frozen Types"]
        UP1["UP-1: wasm/v2 + intrinsics"]
        UP2["UP-2: state-proof/v1"]
        UP3["UP-3: PoS ConsensusContract + precheckOp"]
        UP4["UP-4: FinalityTier ReadView"]
        SHARED["@chronolog-ledger/types + abi + CI skeleton"]
    end

    subgraph W1["Wave 1: 5 Fully Parallel Independent Tracks"]
        TA["Track A (Spec 01): Lean CTIR + Rust/Aeneas SDK + ABI Codegen"]
        TB["Track B (Spec 02): chronolog-wasm/v2 + Asset Kernel + EIP-1559 Fees"]
        TC["Track C (Spec 03): TSA + Malachite PoS + Slashing + FOCIL + Enc Mempool"]
        TD["Track D (Spec 04): State Proofs + $peers + Bridges + $l2 + Dispute Game"]
        TE["Track E (Spec 05): Plonky3/WHIR Prover + chronolog:zk WASM + clean Circuits"]
    end

    subgraph W2["Wave 2: Constitutional Mainnet, Governance, DX & Chaos"]
        W2A["Mainnet CTIR Core Contracts + nanoda Proofs"]
        W2B["$gov + Mainnet Constitutional Genesis"]
        W2C["@chronolog-ledger/react + CLI + 3-Log Mesh Devnet"]
        W2D["E2E Multi-Log Byzantine DST + 4-Layer Qualification"]
    end

    UP1 --> TB
    UP1 --> TE
    UP2 --> TD
    UP3 --> TC
    UP3 --> TB
    UP4 --> W2C
    SHARED --> TA
    SHARED --> TB
    SHARED --> TC
    SHARED --> TD
    SHARED --> TE

    TA --> W2A
    TB --> W2A
    TC --> W2B
    TD --> W2B
    TE --> W2B
    W2A --> W2B
    W2B --> W2C
    W2C --> W2D
```

#### Wave Entry & Exit Gates

| Wave | Parallelizable Work Units | Mandatory Exit Gate Before Next Wave |
| :--- | :--- | :--- |
| **Wave 0** | 1. Upstream PRs in `/home/werg/chronolog` for `UP-1`, `UP-2`, `UP-3`, `UP-4` (can be landed as 4 independent small PRs).<br>2. `@chronolog-ledger/types` + `@chronolog-ledger/abi` with golden CBOR test vectors for all 15 frozen CAS formats and 8 domain prefixes.<br>3. Workspace scaffolding (`pnpm`, Cargo, Lake, pinned toolchains, `nanoda-lean4.wasm` pin). | Upstream `pnpm verify:all` green; golden CBOR round-trip tests green across Node + browser; all 5 Wave-1 tracks can import frozen interfaces from `@chronolog-ledger/types` and `@chronolog-ledger/abi` without modifying Wave-0 files. |
| **Wave 1** | **Track A** (`lean/ChronologLedger/CTIR`, `crates/chronolog-contract-sdk`, `packages/abi` codegen)<br>**Track B** (`crates/chronolog-wasm2-validator`, `packages/wasm-vm`, `packages/asset-kernel`, `packages/fees`)<br>**Track C** (`crates/chronolog-tsa-sequencer`, `crates/chronolog-malachite-pos`, `crates/chronolog-stateright-pos`, `packages/consensus`)<br>**Track D** (`packages/mesh`: `$peers`, state proofs, bridges, `$l2`, `$builders` dispute game)<br>**Track E** (`crates/chronolog-stark-prover`, `crates/chronolog-stark-verifier-wasm`, `packages/zk`, `lean/ChronologLedger/Circuits`) | Each track passes its own Layer 1–4 unit/property/model/proof suite independently against mocked peer tracks using the frozen CAS interfaces from `00-ARCHITECTURE.md`. Zero cross-track file edits required. |
| **Wave 2** | 1. Assemble all constitutional Lean `CTIR` contracts (`$assets`, `$fees`, `$staking`, `$peers`, `$l2`, `$gov`, `ledger.native`, `ledger.bridge`, `ledger.shielded`) and freeze `.export` proofs checked by `nanoda-lean4.wasm`.<br>2. Integrate `@chronolog-ledger/gov` and `@chronolog-ledger/mainnet` genesis ceremony.<br>3. Ship `@chronolog-ledger/react`, `@chronolog-ledger/cli`, `templates/*`, and `@chronolog-ledger/devnet`.<br>4. Run full multi-log Byzantine `DstCluster`, cross-runtime Node/Browser/`workerd` determinism, mutation suite, and 4-layer release gate. | `pnpm verify:all` returns `{ ok: true, complete: true }` across all 4 verification layers, 100% mutation kill rate, and zero failures across all devnet fault-injection scenarios. |

---

## 5. 4-Layer Verification & Release Qualification Matrix

`chronolog-ledger` inherits Chronolog's exact 4-layer verification discipline (`docs/VERIFICATION.md`): every report MUST be both `ok` and `complete`, skipped assertions fail CI, `pnpm verify:changes` enforces path-to-proof obligations on every PR, and deliberate mutations MUST be killed by named assertions or theorems.

### 5.1 Layer 1 — TLA+ Protocol Models (`specs/tla/`, bounded `tla-ts` + Mutation Registry)

Every model in `specs/tla/` must be bijectively registered in `packages/verify/src/tla-specs.test.ts`, reach its minimum explored-state floor, prove all `.cfg`-declared invariants/properties, and produce named counterexample traces for every deliberate mutation:

| Model (`specs/tla/`) | Core Safety & Liveness Obligations | Mandatory Refuted Mutations |
| :--- | :--- | :--- |
| `AssetConservation.tla` | Total supply conservation per asset ID; no `Bucket` survives invocation return (`ledger:unconsumed_bucket`); atomic rollback on crash/reentrancy; strict partition isolation. | Leaked `Bucket` not rolling back; double-spend of consumed `Bucket`; cross-partition write mutating settled `Vault`. |
| `Eip1559FeeMarket.tla` | Base fee stays within per-block adjustment bounds; strict monotonic author nonces; storage deposit escrow never goes negative; `precheckOp` agrees with execution solvency. | Nonce replay accepted; fee debit skipped on reverted tx; base fee unbounded jump; storage deposit underflow. |
| `PosEpochSlashing.tla` | No two conflicting blocks finalized at same height under `<1/3` Byzantine stake; epoch validator set matches `$staking` snapshot; `unbondingEpochs > slashEvidenceWindowEpochs`; equivocation always slashable within window. | Quorum computed by node count instead of stake weight; unbonding before slash window closes; stale epoch validator signing new epoch. |
| `EncryptedMempoolReveal.tla` | `chronolog-encrypted-tx/v1` decrypts only after BFT commit of ciphertext batch; deterministic execution order matches committed batch; no selective drop after reveal. | Early decryption before commit; reordering revealed ops by plaintext content; silent drop of valid revealed op. |
| `L2OptimisticAndEscape.tla` | Pending `chronolog-l2-anchor/v1` cannot finalize before challenge window `Δ`; valid `$builders` fraud proof rolls back anchor and slashes proposer; forced-inclusion queue cannot be censored indefinitely (`consensus:forced_inclusion_missed`). | Early finalization before `Δ`; ignoring upheld `$builders` refutation; sequencer skipping forced-inclusion watermark. |
| `MeshBridgePackets.tla` | `chronolog-bridge-packet/v1` delivered at most once (`mesh:packet_replayed`); timeout refund mutually exclusive with destination delivery; forked child log cannot forge parent `logId` receipts. | Replayed packet minting twice; refund + delivery both succeeding; forged packet from child fork accepted under parent `logId`. |
| `ConstitutionalGovernance.tla` | Proposal executes only after `voting` + `timelock` + pre-vote proof gate; voting power pinned to `snapshotEpoch`; `$seals.specs` never weakened (`seal_cannot_weaken`); `emergency_quarantine` auto-expires and never touches user `Vault`s or `$gov`. | Executing before timelock; flash-loan vote power after snapshot; weakening a `governance: 'sealed'` spec; quarantine seizing a `Vault` or blocking `$l2` forced inclusion. |

### 5.2 Layer 2 — Symbolic Cryptographic Protocol Models (`specs/crypto/`, Tamarin 1.12.0 & ProVerif 2.05)

Executed via `pnpm verify:crypto` with pinned, checksum-verified native Tamarin and ProVerif binaries (requiring proved lemmas + reachable anti-vacuity sanity lemmas + negative controls):

| Model (`specs/crypto/`) | Tool | Proved Security Lemmas | Mandatory Negative Controls |
| :--- | :--- | :--- | :--- |
| `pq_encrypted_mempool.pv` | ProVerif 2.05 | Indistinguishability / secrecy of `chronolog-encrypted-tx/v1` plaintext prior to epoch threshold reveal under pure ML-KEM-768; binding to `(logId, epoch, height)`. | Compromised `>= 2/3` threshold shares (must show plaintext recovery); missing `logId` binding (must show cross-log replay). |
| `shielded_side_log_bridge.spthy` | Tamarin 1.12.0 | Value conservation and sender/recipient unlinkability for `chronolog-shielded-note/v1` across Private Side Log ↔ Mainnet L1; nullifier (`chronolog-ledger/nullifier/v1`) double-spend impossibility; blind-host zero-knowledge of private side-log membership. | Reused nullifier randomness (must show double-spend trace); unblinded note commitment (must show linkability). |
| `bridge_fork_isolation.spthy` | Tamarin 1.12.0 | Forked child log cannot synthesize valid `chronolog-bridge-packet/v1` (`chronolog-ledger/bridge-pkt/v1`) or `chronolog-state-proof/v1` accepted by `$peers` under parent's `logId`. | Missing `originLogId` domain separation (must produce cross-fork forgery attack). |
| `da_committee_binding.pv` | ProVerif 2.05 | `chronolog-da-cert/v1` (`chronolog-ledger/da-att/v1`) unforgeably binds CAS blob root, L2 `logId`, and epoch under ML-DSA-65 quorum. | Forged quorum below threshold; swapped blob hash with reused attestation. |

### 5.3 Layer 3 — Implementation Equivalence, Stateright, Differential Fuzzing, DST & Cross-Runtime Determinism

| Suite | Scope & Concrete Checks | Command |
| :--- | :--- | :--- |
| **Rust Stateright (`chronolog-stateright-pos`)** | Explores the **production** `chronolog-malachite-pos` transition engine under stake-weighted voting, epoch handover, equivocation, crash/recovery, and strict journal persistence acknowledgments (plus an unsafe publication-order mutation that must fail). | `pnpm test:stateright` |
| **Differential `CTIR` vs `chronolog-wasm/v2`** | `fast-check` generates random valid and adversarial inputs for every constitutional contract and asserts byte-identical post-state, linear asset balances, gas consumption, and error codes between the Lean `CTIR` reference evaluator and the emitted `chronolog-wasm/v2` binary. | `pnpm test:diff-ctir` |
| **Differential Asset Kernel, Fees & State Proofs** | Stateful `fast-check` oracles over `chronolog:asset` (`Vault`/`Bucket`/`Cap`, reentrancy, partial aborts), `$fees` EIP-1559 + storage rent, and `chronolog-state-proof/v1` inclusion/non-inclusion proofs vs raw `chronolog-cas-map/v1` trees. | `pnpm test:fuzz` |
| **STARK Verifier Adversarial Fuzzing** | Tests `chronolog:zk` (`chronolog-stark-verifier-wasm`) on valid proofs, bit-flipped transcripts, mismatched `chronolog-ledger/stark-pub/v1` inputs, unsupported `chronolog-stark-vk/v1`, and spent nullifiers (`zk:invalid_proof`, `zk:unsupported_vk`, `zk:public_input_mismatch`, `zk:nullifier_spent`). | `pnpm test:zk-fuzz` |
| **Multi-Log Byzantine `DstCluster`** | Deterministic discrete-event simulator running Mainnet L1 (4 validators, 1 Byzantine) + Optimistic/ZK L2 (censoring/forging TSA sequencer + honest watcher) + Private Side Log (blind host + shielded exits) under network partitions, reordering, virtual clock skew, sudden crash & cold reopen, with closed-loop `chronolog-trace/v1` validation against Layer-1 TLA+ models. | `pnpm test:dst-mesh` |
| **Cross-Runtime Tier-1 Determinism** | Executes identical `chronolog-wasm/v2` contracts, Asset Kernel traces, `chronolog-state-proof/v1` verifications, `chronolog:zk` STARK checks, and `nanoda-lean4.wasm` certificate checks on **Node 24**, **Chromium**, **Firefox**, **WebKit**, and **Cloudflare `workerd`**, asserting bit-for-bit identical output digests and identical fuel/stack boundaries (`--require-all` fails if any host is missing). | `pnpm test:determinism --require-all` |
| **Implementation & Proof Mutations** | Applies deliberate defects across `tools/mutations/{ctir,wasm2,assets,fees,consensus,mesh,zk,gov}.json` (fresh Vitest / Cargo / Lean run per mutant). Requires 100% killed rate; any survivor or invalid mutant fails CI. | `pnpm test:mutations --json artifacts/mutations.json` |

### 5.4 Layer 4 — Lean 4 Proofs & On-Log `nanoda-lean4.wasm` Verification

1. **Unbounded Lean 4 Proofs (`lean/ChronologLedger/`):**
   * **Core & Constitutional Contracts (`CTIR`):** Termination, gas-bound soundness, linear asset conservation, supply caps, fee solvency, epoch slashing soundness, bridge replay safety, governance timelock & seal monotonicity, and `CTIR → chronolog-wasm/v2` emitter correctness theorems.
   * **Rust Contracts (`Charon` + `Aeneas`):** Machine-checked functional correctness and asset conservation theorems for reference `no_std` Rust templates (`treasury.rs`).
   * **PQ STARK Circuits (`clean` / `zkLean`):** Soundness and completeness proofs for ML-DSA-65 quorum aggregation, L2 transition validity, and `chronolog-shielded-note/v1` conservation circuits.
2. **Independent On-Log Kernel Checking (`nanoda-lean4.wasm`):**
   * `pnpm verify:lean-export` compiles all Lean modules with `-DwarningAsError=true`, regenerates every `.export` artifact, verifies byte-for-byte parity with `lean/exports/*.export`, audits axiom usage (strictly subset of `["propext", "Classical.choice", "Quot.sound"]`, zero `sorry`), and runs every `chronolog-proof-cert/v1` through Chronolog's fuel-metered `nanoda-lean4.wasm` (`wasi-cas-v1`) on both Node (dynamic) and Chromium/`workerd` (static precompiled `WebAssembly.Module`).

### 5.5 Release Qualification Matrix

| Release Target | Mandatory Passing Gates | Blocking Criteria |
| :--- | :--- | :--- |
| **PR / Merge to `main`** | `pnpm verify:changes`, `pnpm lint`, `pnpm typecheck`, `pnpm test:strict`, `pnpm test:mutations` (affected groups), `pnpm verify:formal` (Layer 1 + `nanoda-lean4.wasm`), `pnpm build`, `pnpm docs:check`. | Any missing proof/test for changed paths (`verify:changes`), any surviving mutant, any skipped assertion, or any float instruction in `ledger-strict` WASM. |
| **Devnet / Nightly Qualification** | All PR gates + `pnpm verify:crypto` (native Tamarin + ProVerif) + `pnpm verify:lean-export` + `pnpm test:stateright` + `pnpm test:dst-mesh` + `chronolog-ledger devnet fault` full matrix. | Any failed symbolic lemma/negative control, stale Lean export, Stateright counterexample, or unrecovered fault-injection scenario. |
| **Public Testnet / Mainnet Release Candidate** | `pnpm verify:all` (strict complete JSON reports for all 4 layers + full mutation suite) + `pnpm test:determinism --require-all` (Node + Chromium + Firefox + WebKit + `workerd`) + independent reproducible genesis assembly by ≥3 distinct operators matching identical `logId` + external audit of `chronolog-wasm2-validator`, `ctir` emitter, and `chronolog-stark-verifier-wasm`. | Any `{ ok: false }` or `{ complete: false }` report, any cross-runtime digest divergence, any non-reproducible genesis or WASM build hash, or any non-allowlisted Lean axiom. |
