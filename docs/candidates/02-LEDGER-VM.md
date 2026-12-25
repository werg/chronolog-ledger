# 02 — Chronolog Ledger VM (`chronolog-wasm/v2`, Asset Kernel, Access Lists & Gas Market)

**Status:** Draft Specification v0.1  
**Depends On:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md) (Frozen Shared Contracts), [Chronolog CRDT & State Contract](../../../chronolog/docs/CRDT_CONTRACT.md) §3–§4  
**Downstream Consumers:** Spec 01 (`CTIR` / Rust compilation target), Spec 03 (Consensus `precheckOp` & settled-height fee adjustment), Spec 04 (`chronolog:merkle` state proofs), Spec 05 (`chronolog:zk` PQ STARK verifier), Spec 06 (Mainnet genesis & `$fees`/`$assets` governance)  
**Tier Classification:** **Tier 1 (Pure Deterministic Core)** — zero host-native dependencies (`.node` addons, `node-gyp`), bit-identical execution across Node.js, browsers, and Cloudflare `workerd`.

---

## 0. Architectural Integration with Chronolog

`chronolog-ledger` does **not** fork or replace Chronolog's `TopicKernel` or `WasmSandbox`. Instead, it extends them via Upstream Hooks **UP-1** (`@chronolog/records` + `@chronolog/materializer`) and **UP-3** (`@chronolog/authority` + `@chronolog/materializer`) while preserving every existing Chronolog invariant:

1. **Single Executor & One Meter:** Every `chronolog-wasm/v2` contract executes inside `WasmSandbox` under the invocation's single `FuelMeter` (`@chronolog/materializer`) parameterized by a sovereign `CostSchedule` (`chronolog-cost-schedule/v1`, `@chronolog/kernel`). `UsageVector` counters are deterministic and preserved across rollbacks.
2. **Deterministic Rejection vs. Host Fault Isolation:** Contract rejections, VM traps (`vm:fuel_exhausted`, `vm:stack_exhausted`, `vm:limit`, `wasm2:float_forbidden`), and ledger invariant traps (`ledger:unconsumed_bucket`, `ledger:access_list_violation`, `ledger:reentrancy_blocked`, `ledger:gas_limit_exceeded`) are **deterministic outcomes** that roll back state mutations while charging gas. Missing CAS nodes (`MissingDependencyError` / `CasMissingNodeError`) and host OOM (`HostFaultError` / `__chronolog_grow_refused != 0`) are **uncatchable device faults** that halt materialization before the operation and NEVER decide an outcome.
3. **Strict Partition Isolation:** Public `$*` control topics (`$assets`, `$fees`, `$staking`, `$peers`, `$l2`, `$gov`, plus built-in `$reducers`, `$admission`, `$seals`, `$keys`, `$publications`, `$mounts`, `$builders`) live in the `public` partition. Application contracts execute strictly inside their assigned consensus/encryption partition; cross-partition writes fail with `settlement:cross_partition_write`.
4. **Merkle Commitment Parity:** `$assets` and `$fees` state commit into `chronolog-state/v2` (`topicHash` + `partitionRoot` + `stateRoot`) and `chronolog-exec/v4` (`LiveExecutionPartition` with O(1) `mark()` / `rewind()`).

### 0.1 End-to-End Ledger Transaction Execution Pipeline

```mermaid
flowchart TD
    A["Signed Operation arrives at RPC / Relay / Mempool"] --> B["UP-3: precheckOp() (Read-Only Gate)"]
    B -- "Invalid sig / nonce / fee / size" --> X1["Drop from Mempool (No Consensus Inclusion)"]
    B -- "Valid" --> C["Consensus Settlement (Spec 03: TSA / Malachite BFT)"]
    C --> D["Partition Dispatch & Conflict-Graph Scheduler"]
    D --> E["Pre-Exec Ledger Checks: Nonce, AccessList, Fee Escrow Withdraw"]
    E -- "ledger:invalid_nonce / ledger:insufficient_fee" --> X2["Record Deterministic Rejection (Zero State Mutation)"]
    E -- "Escrow Locked" --> F["Instantiate chronolog-wasm/v2 Frame + AssetKernelFrame + CallStackGuard"]
    F --> G["Execute reduce() + Synchronous Sub-Calls (Checked AccessList & Reentrancy)"]
    G -- "HostFaultError / MissingDependencyError" --> HALT["Halt Before Op (Device Fault / Fetch CAS)"]
    G -- "Revert / Trap / Gas Exhausted" --> RB["Atomic Rollback of Topics, Vaults, Staged CAS & Effects"]
    G -- "Return OK" --> LIN{"End-of-Tx Linear Check: liveBuckets.size == 0?"}
    LIN -- "No (> 0 live buckets)" --> RB2["Abort: ledger:unconsumed_bucket -> Atomic Rollback"]
    LIN -- "Yes" --> DEP["Compute State Storage Byte Delta & Apply Deposit / Refund"]
    DEP -- "Insufficient Deposit / Over maxTopicStateBytes" --> RB
    DEP -- "OK" --> SET["Settle Gas Fee (Burn / Treasury / Proposer / Validator Pool) + Refund Unused Escrow"]
    RB --> SET
    RB2 --> SET
    SET --> CMT["Commit Partition Root, Nonce Increment & Execution Receipt"]
    CMT --> HEND["End of Settled Height h: EIP-1559 Base Fee Update B_{h+1}"]
```

---

## 1. `chronolog-wasm/v2` Strict Ledger Profile & Upstream Hook `UP-1`

### 1.1 Upstream Hook `UP-1` Contract (`@chronolog/records` + `@chronolog/materializer`)

`UP-1` introduces four minimal, backward-compatible extensions to Chronolog's existing packages:

#### 1.1.1 `@chronolog/records` (`packages/records/src/cas-objects.ts`)

```ts
export type ChronologWasmAbi = 'chronolog-wasm/v1' | 'chronolog-wasm/v2' | 'wasi-proc-v3'

export type ChronologWasmProfile = 'standard' | 'ledger-strict'

// Extended ChronologBuiltinName allowlist (additive; existing packages unaffected)
export type ChronologLedgerBuiltinName =
  | 'chronolog:asset'
  | 'chronolog:math256'
  | 'chronolog:merkle'
  | 'chronolog:zk'

export interface ChronologPackageWasmEntry {
  readonly entry: string
  readonly abi: ChronologWasmAbi
  /** Required when abi === 'chronolog-wasm/v2'; must be 'ledger-strict' on ledger partitions. */
  readonly profile?: ChronologWasmProfile
  /** CAS reference to a canonical `chronolog-wasm-manifest/v2` record. */
  readonly manifestRef?: string
}
```

#### 1.1.2 `@chronolog/materializer` (`wasm-instrumentation.ts` & `wasm-sandbox.ts`)

```ts
export interface InstrumentWasmOptions {
  // Existing fields preserved verbatim:
  readonly allowExceptions?: boolean
  readonly allowWasiImports?: boolean
  readonly allowPagesImports?: boolean
  readonly allowProcImports?: boolean
  readonly allowHttpWait?: boolean
  readonly memoryMaxBytes?: number

  // UP-1 Strict Ledger Extensions:
  /** Reject every f32/f64 type, constant, and instruction with `wasm2:float_forbidden`. */
  readonly forbidFloats?: boolean
  /** Reject reference-type instructions (`ref.*`, `table.get|set`, `select t`, `externref`). */
  readonly forbidReferenceTypes?: boolean
  /** Explicit per-namespace import allowlist (replaces default `chronolog` set when provided). */
  readonly allowedImports?: ReadonlyMap<string, ReadonlySet<string>>
  /** Static module ceilings enforced before WebAssembly.Module compilation. */
  readonly staticBounds?: {
    readonly maxModuleBytes?: number      // default: 2_097_152 (2 MiB)
    readonly maxFunctions?: number        // default: 4_096
    readonly maxLocalsPerFunction?: number // default: 8_192
    readonly maxTableElements?: number    // default: 4_096
    readonly maxCallDepth?: number        // default: WASM_MAX_CALL_DEPTH (1024)
  }
  /** Optional opcode-class weights from CostSchedule.wasmOpcodeWeights. */
  readonly opcodeWeights?: {
    readonly base: number
    readonly memory: number
    readonly call: number
    readonly branch: number
  }
}

export interface WasmIntrinsicHostView {
  readonly memory: () => Uint8Array
  readonly checkedBounds: (view: Uint8Array, ptr: number, len: number) => { readonly start: number; readonly end: number }
  readonly chargeFuel: (kind: UsageCounterKind, delta: number, gasUnits?: number) => void
  readonly readOnly: boolean
  readonly accessList: WasmAccessListEnforcer | null
  readonly logId: string
  readonly partition: CasPartition
  readonly cas: ContentAddressedStore
  readonly onMissingCas: (hash: string) => never
}

export interface WasmIntrinsicPlugin {
  /** Import module name in WASM, e.g. 'chronolog_asset', 'chronolog_math256', 'chronolog_crypto', 'chronolog_merkle', 'chronolog_zk'. */
  readonly importModule: string
  /** Canonical builtin name in `chronolog-wasm-manifest/v2`, e.g. 'chronolog:asset'. */
  readonly builtinName: string
  /** Exact function signatures validated at load time against the WASM Type+Import sections. */
  readonly signatures: ReadonlyMap<string, { readonly params: readonly number[]; readonly results: readonly number[] }>
  /** Bind deterministic host functions for a single invocation instance. */
  bind(view: WasmIntrinsicHostView): Record<string, (...args: number[]) => number | bigint>
}

export interface WasmIntrinsicRegistry {
  register(plugin: WasmIntrinsicPlugin): void
  getByBuiltin(builtinName: string): WasmIntrinsicPlugin | undefined
  getByImportModule(importModule: string): WasmIntrinsicPlugin | undefined
}

export interface WasmAccessListEnforcer {
  assertRead(topic: string, keyPath: readonly (string | Uint8Array)[]): void
  assertWrite(topic: string, keyPath: readonly (string | Uint8Array)[]): void
  assertVaultRead(vaultIdHex: string): void
  assertVaultWrite(vaultIdHex: string): void
}
```

`WasmSandboxOptions` adds `readonly intrinsicRegistry?: WasmIntrinsicRegistry`. `WasmSandbox` adds `invokeLedgerV2(input: WasmV2InvocationInput): WasmV2InvocationResult`, caching instrumented modules keyed by `(wasmHash, profileDigest, opcodeWeightsHash)`.

---

### 1.2 `chronolog-wasm-manifest/v2` Canonical CAS Schema

Every `chronolog-wasm/v2` contract deployed in `$reducers` is referenced via a canonical CBOR CAS object with format tag `chronolog-wasm-manifest/v2`:

```ts
export interface ChronologWasmManifestV2 {
  readonly format: 'chronolog-wasm-manifest/v2'
  readonly v: 2
  readonly abi: 'chronolog-wasm/v2'
  readonly profile: 'ledger-strict'
  /** CAS ref (`cas:sha256-<64-hex>`) of the raw, uninstrumented `.wasm` binary. */
  readonly wasmRef: string
  /** Exact byte length of the raw `.wasm` binary (<= staticBounds.maxModuleBytes). */
  readonly wasmByteLength: number
  /**
   * SHA-256 hex digest of the canonical float-free validation transcript:
   * `sha256(cbor(['chronolog-wasm-manifest/v2:verified', wasmRef, declaredIntrinsics, staticBounds]))`
   * Checked at load time after passing the `ledger-strict` validator.
   */
  readonly floatFreeChecksum: string
  /** Strictly sorted list of required host intrinsic modules, e.g. ['chronolog:asset', 'chronolog:math256']. */
  readonly declaredIntrinsics: readonly string[]
  /** Static resource ceilings committed by the contract author (must be <= log genesis limits). */
  readonly staticBounds: {
    readonly maxMemoryBytes: number       // Multiple of 65_536; >= declared memory max
    readonly maxCallDepth: number         // <= WASM_MAX_CALL_DEPTH (1024)
    readonly maxStaticGasPerCall: number | null // Optional compile-time WCET bound (always populated for Lean CTIR)
  }
  /** CAS ref to `chronolog-abi/v1` (Spec 01) defining commands, queries, and static access templates. */
  readonly abiRef: string
  /** Optional CAS ref to `chronolog-proof-cert/v1` (Spec 01) for `$seals.specs` verification. */
  readonly proofCertRef: string | null
  /** Optional explicit opt-in list of read-only query method names permitted during active mutable call frames (§3.6). */
  readonly allowReadOnlyReentrancyQueries: readonly string[]
}
```

**Load-Time Binding Rule:** Before executing any method on a `chronolog-wasm/v2` binding, `WasmSandbox` resolves `manifestRef`, verifies `format === 'chronolog-wasm-manifest/v2'`, verifies `wasmRef` bytes match `wasmByteLength`, runs `prepareWasmModule(wasmBytes, ledgerStrictOptions)`, verifies `declaredIntrinsics` is a superset of the module's actual WASM imports (and a subset of the log/package's permitted `builtins`), and checks `floatFreeChecksum`. Any mismatch rejects deterministically (`vm:module_rejected` or `wasm2:float_forbidden`).

---

### 1.3 Load-Time Validation Rules (`profile: 'ledger-strict'`)

When `instrumentWasmModule` runs with `forbidFloats: true` and `forbidReferenceTypes: true` (the `ledger-strict` profile), it performs a single-pass deterministic binary decode over the raw WASM module **before** `WebAssembly.Module` compilation:

#### 1.3.1 Permitted vs. Forbidden Value Types

| WASM Type Byte | Meaning | `ledger-strict` Verdict | Error Code |
| :---: | :--- | :--- | :--- |
| `0x7f` | `i32` | **Allowed** | — |
| `0x7e` | `i64` | **Allowed** | — |
| `0x7d` | `f32` | **Rejected** | `wasm2:float_forbidden` |
| `0x7c` | `f64` | **Rejected** | `wasm2:float_forbidden` |
| `0x7b` | `v128` (fixed-width 128-bit integer SIMD under `chronolog-wasm-rules/v1`) | **Allowed** (float-lane SIMD rejected with `wasm2:float_forbidden`; relaxed SIMD `0xfd >= 0x100` rejected with `relaxed_simd`; `v128` on host boundary rejected with `v128_boundary`) | — |
| `0x70` | `funcref` | Allowed **ONLY** as Table element type (Section 4) for MVP `call_indirect`; **Rejected** in types, locals, globals, block types, `ref.*` | `vm:module_rejected` (`reference_types_forbidden`) |
| `0x6f` | `externref` | **Rejected everywhere** | `vm:module_rejected` (`reference_types_forbidden`) |
| `0x69` / others | `exnref` / GC / typed refs | **Rejected everywhere** | `vm:module_rejected` (`valtype_0x...`) |

#### 1.3.2 Exhaustive Floating-Point Rejection Matrix (`wasm2:float_forbidden`)

Any occurrence of the following anywhere in the Type, Global, Element, Data, or Code sections MUST immediately throw `WasmModuleRejectedError('wasm2:float_forbidden')`, which `WasmSandbox.invokeLedgerV2` surfaces as the canonical error code **`wasm2:float_forbidden`**:

1. **Value types:** `0x7d` (`f32`) or `0x7c` (`f64`) in function signatures, global types, local declarations, or inline block result types.
2. **Float memory loads/stores:** `0x2a` (`f32.load`), `0x2b` (`f64.load`), `0x38` (`f32.store`), `0x39` (`f64.store`).
3. **Float constants (code & const exprs):** `0x43` (`f32.const`), `0x44` (`f64.const`).
4. **Float comparisons:** `0x5b` through `0x66` (`f32.eq..f32.ge`, `f64.eq..f64.ge`).
5. **Float unary & binary arithmetic:** `0x8b` through `0xa6` (`f32.abs..f32.copysign`, `f64.abs..f64.copysign`).
6. **Float conversions & reinterpretations:**
   - `0xa8..0xab` (`i32.trunc_f32_s/u`, `i32.trunc_f64_s/u`)
   - `0xae..0xb1` (`i64.trunc_f32_s/u`, `i64.trunc_f64_s/u`)
   - `0xb2..0xbf` (`f32.convert_i32/i64`, `f32.demote_f64`, `f64.convert_i32/i64`, `f64.promote_f32`, `i32.reinterpret_f32`, `i64.reinterpret_f64`, `f32.reinterpret_i32`, `f64.reinterpret_i64`)
   - `0xfc` sub-opcodes `0x00..0x07` (`i32/i64.trunc_sat_f32/f64_s/u`).

> **Instrumentation Invariant (Float-Free Rewritten Output):** In v1 (`wasm-instrumentation.ts:560`), `instrumentFunctionBody` unconditionally appends `scratchF32` (`0x7d`) and `scratchF64` (`0x7c`) locals for NaN canonicalization. Under `forbidFloats: true`, **neither `scratchF32` nor `scratchF64` is emitted**—only two `i32` scratch locals (`scratchI32` for bulk length / grow delta, `scratchGrow` for `memory.grow` result) are appended. Thus the instrumented WASM binary itself passes the `ledger-strict` float-free check idempotently.

#### 1.3.3 Permitted vs. Forbidden WASM Features & Sections

- **Permitted instructions:** WASM 1.0 MVP integer control/numeric/memory ops (`i32`/`i64`), sign-extension ops (`0xc0..0xc4`), and bulk linear-memory ops (`0xfc` sub-opcodes `8` `memory.init`, `9` `data.drop`, `10` `memory.copy`, `11` `memory.fill` on memory index `0`).
- **Forbidden instructions & extensions (all rejected with `vm:module_rejected`):**
  - SIMD & Relaxed SIMD (`0xfd`)
  - Threads / Atomics (`0xfe`) and Shared Memory (`limits.flags & 0x02`)
  - Memory64 (`limits.flags & 0x04`) and Multi-Memory (`memidx !== 0` or `align & 0x40`)
  - Reference Types instructions (`0x1c` `select t`, `0x25` `table.get`, `0x26` `table.set`, `0xd0` `ref.null`, `0xd1` `ref.is_null`, `0xd2` `ref.func`) and Table bulk ops (`0xfc` sub `>= 12`)
  - Exception Handling (`0x06..0x0a`, `0x18`, `0x19`, `0x1f`, Tag section `13`)
  - Tail Calls (`0x12`, `0x13`), WASM GC (`0xfb`), Start Section (Section `8` — forbidden so module instantiation executes zero unmetered code)
  - Custom Sections (Section `0`): stripped prior to compilation; raw module size still counts against `maxModuleBytes`.
  - Reserved Export Names: modules MUST NOT export `__chronolog_fuel`, `__chronolog_depth`, or `__chronolog_grow_refused`.
- **Memory & Table Limits:**
  - Exactly **1** linear memory (defined, not imported), which MUST declare an explicit `max` page count (`flags === 0x01`) with `max * 65_536 <= min(manifest.staticBounds.maxMemoryBytes, host.maxMemoryBytes)`. Exceeding `host.maxMemoryBytes` returns `vm:limit`.
  - At most **1** `funcref` table (for `call_indirect`), with `max <= staticBounds.maxTableElements` (default `4_096`) and constant-offset active element segments only.
- **Import Validation:**
  - Every import MUST be a function import (`kind === 0x00`) whose `(module, name)` is present in `declaredIntrinsics` AND whose WASM `(params, results)` signature matches the intrinsic plugin's pinned signature **byte-for-byte** (using `visitWasmFunctionImports`).

#### 1.3.4 Deterministic Call-Depth & Fuel Instrumentation

1. **Call-Depth Accounting (`vm:stack_exhausted`):**
   - Mirrors `wasm-instrumentation.ts` using mutable `i32` global `__chronolog_depth` (zeroed on every export entry).
   - Frame weight for function `f`:
     $$\text{weight}(f) = 1 + \left\lfloor \frac{\text{paramCount}(f) + \text{declaredLocals}(f) + 2}{16} \right\rfloor$$
     (using `WASM_LOCALS_PER_DEPTH_UNIT = 16` and accounting for the 2 injected `i32` scratch locals).
   - At function entry: `__chronolog_depth += weight(f); if (__chronolog_depth > maxCallDepth) unreachable`.
   - At every `return` and body exit (via wrapper `block`): `__chronolog_depth -= weight(f)`.
   - On trap with `__chronolog_depth > maxCallDepth` (or engine stack overflow), `WasmSandbox` throws `WasmStackExhaustedError` → deterministic code **`vm:stack_exhausted`**.

2. **Instruction-Class Fuel Instrumentation (`vm:fuel_exhausted` / `ledger:gas_limit_exceeded`):**
   - Mutable `i64` global `__chronolog_fuel` holds remaining weighted WASM instruction units.
   - Inside every basic block (bounded by function entry, `loop`, `else`, non-final `end`), each opcode accumulates its integer weight from `CostSchedule.wasmOpcodeWeights`:
     - `call` (`0x10`), `call_indirect` (`0x11`): `weights.call` (default `8`)
     - `br`, `br_if`, `br_table`, `if`, `loop`: `weights.branch` (default `2`)
     - `i32/i64.load*`, `i32/i64.store*`, `memory.size`, `memory.grow`, `memory.copy`, `memory.fill`, `memory.init`: `weights.memory` (default `3`)
     - All other permitted MVP/sign-ext instructions: `weights.base` (default `1`)
   - Bulk memory ops (`memory.copy`, `memory.fill`, `memory.init`) additionally charge `len >>> 6` (`WASM_BULK_BYTES_SHIFT = 6`, i.e., 1 unit per 64 bytes) dynamically before executing.
   - When `__chronolog_fuel < 0`, the injected sequence traps with `unreachable`. On exit/trap, `WasmSandbox` settles exact consumed `wasmOps` into `FuelMeter` (which also tracks `Gas`, §4.1).

3. **Deterministic Memory Growth Refusal (`HostFaultError` vs. `vm:limit`):**
   - Every `memory.grow` is followed by `growCheckSequence` (`__chronolog_grow_refused`): if `memory.grow` returns `-1` while `currentPages + delta <= declaredMaxPages`, the host itself ran out of RAM → sets `__chronolog_grow_refused = 1` and traps → `WasmSandbox` raises **`HostFaultError`** (halts before op; never decides outcome). If `currentPages + delta > declaredMaxPages`, `memory.grow` deterministically returns `-1` on every host.

---

### 1.4 Canonical Binary ABI (`chronolog-wasm/v2`)

Unlike `chronolog-wasm/v1` (which passes JSON text), `chronolog-wasm/v2` uses **canonical CBOR** (`@chronolog/canonical`, RFC 8949 §4.2 deterministic encoding: definite lengths, shortest integer encodings, lexicographically sorted map keys, zero CBOR floats—major type 7 values `25..27` are rejected on decode!).

#### 1.4.1 Module Exports

| Export Name | WASM Signature | Required? | Semantics |
| :--- | :--- | :---: | :--- |
| `memory` | `WebAssembly.Memory` | **Yes** | Linear memory with declared `max` (`<= maxMemoryBytes`). |
| `alloc` | `(len: i32) -> i32` | **Yes** | Allocates `len` contiguous bytes in linear memory; returns non-zero pointer (or traps on OOM). |
| `dealloc` | `(ptr: i32, len: i32) -> ()` | Optional | Host MAY call to reclaim scratch buffers; not required since each invocation uses a fresh instance. |
| `reduce` | `(in_ptr: i32, in_len: i32) -> i64` | **Yes** | State-mutating command entrypoint. Returns packed `i64`: `(out_ptr << 32) | out_len`. |
| `query` | `(in_ptr: i32, in_len: i32) -> i64` | **Yes** | Read-only query entrypoint. Host sets `readOnly = true`. |
| `precheck` | `(in_ptr: i32, in_len: i32) -> i64` | Optional | Fast read-only mempool gate (§4.4). Must complete within `policy.precheckMaxGas`. |
| `describe` | `() -> i64` | **Yes** | Returns canonical CBOR `chronolog-abi/v1` schema or its `cas:sha256-...` reference. |
| `on_conflict` | `(in_ptr: i32, in_len: i32) -> i64` | Optional | Deterministic conflict handler for application-level conflicts. |

#### 1.4.2 Canonical CBOR Request & Response Envelopes

**`V2ReduceRequest` (Host → Contract `reduce`):**
```ts
interface V2ReduceRequest {
  readonly v: 2
  readonly logId: Uint8Array                // bstr(32)
  readonly partition: string                // 'public' or opaque 64-hex group id
  readonly topic: string                    // Target topic name
  readonly method: string                   // Command name from chronolog-abi/v1
  readonly arguments: CborValue             // Canonical CBOR command arguments (float-free)
  readonly tx: {
    readonly opId: Uint8Array               // bstr(32)
    readonly operationId: Uint8Array        // bstr(32)
    readonly author: Uint8Array             // bstr(1952) ML-DSA-65 pubkey or 32-byte authorId hash
    readonly authorId: Uint8Array           // bstr(32) = sha256(authorPubkey)
    readonly authorTimestampMs: bigint      // u64 (author timestamp, or 0 in append-only BFT if omitted)
    readonly settledHeight: bigint          // u64 (height of current settlement batch, 0 if eventual)
    readonly nonce: bigint                  // u64 account sequence nonce
    readonly updateIndex: number            // u32
    readonly callerTopic: string | null     // null for top-level tx; parent topic name for subcall
  }
  readonly incomingBuckets: readonly number[] // u32[] linear Bucket handles transferred into this frame
  readonly incomingCaps: readonly number[]    // u32[] Cap handles transferred into this frame
  readonly config: CborValue | null           // Pinned binding config from $reducers.topics[topic].config
}
```

**`V2ReduceResponse` (Contract → Host):**
```ts
type V2ReduceResponse =
  | {
      readonly ok: true
      /** Optional return value (for subcalls) or null. */
      readonly result: CborValue | null
      /** Linear Bucket handles explicitly transferred back to the caller (MUST be empty for top-level tx!). */
      readonly returnedBuckets: readonly number[]
      /** Cap handles returned to the caller (MUST be empty for top-level tx). */
      readonly returnedCaps: readonly number[]
    }
  | {
      readonly ok: false
      /** Namespaced lowercase snake-case error code (e.g. 'app:order_expired' or canonical ledger code). */
      readonly code: string
      /** Bounded UTF-8 diagnostic string (<= 512 bytes). */
      readonly detail?: string
    }
```

> **State Persistence Model for `chronolog-wasm/v2`:** Unlike `v1` reducers that pass the entire topic state JSON on every call, `v2` contracts read and write granular keys through `chronolog.state_get` / `chronolog.state_set` / `chronolog.state_del` (backed by `chronolog-cas-map/v1` inside `LiveExecutionPartition` and strictly gated by `accessList`, §3). This eliminates $O(\text{total state})$ marshalling overhead and enables minimal Merkle witnesses and parallel execution.

#### 1.4.3 Deterministic Trapping vs. Intentional Rejection vs. Host Faults

| Failure Category | Trigger | State Rollback? | Gas Charged? | Recorded Outcome |
| :--- | :--- | :---: | :---: | :--- |
| **Intentional Rejection** | Contract returns `{ ok: false, code }` or calls `chronolog.revert(ptr, len)` | **Yes (full)** | **Yes** | `rejected` with contract `code` |
| **Deterministic Ledger Trap** | `ledger:unconsumed_bucket`, `ledger:invalid_bucket_handle`, `ledger:capability_denied`, `ledger:insufficient_balance`, `ledger:supply_overflow`, `ledger:access_list_violation`, `ledger:reentrancy_blocked`, `ledger:gas_limit_exceeded` | **Yes (full)** | **Yes** | `rejected` with exact `ledger:*` code |
| **Deterministic VM Trap** | `unreachable`, `i32.div_s` by 0, OOB linear memory, `wasm2:float_forbidden`, `vm:fuel_exhausted`, `vm:stack_exhausted`, `vm:limit`, `vm:invalid_output` | **Yes (full)** | **Yes** | `rejected` with exact `vm:*` / `wasm2:*` / `reducer:crash` code |
| **Host / Availability Fault** | `MissingDependencyError`, `CasMissingNodeError`, `HostFaultError`, `__chronolog_grow_refused != 0` | **Yes (op not committed)** | **No (op halted)** | **NOT recorded** — kernel halts before op until dependency/host recovers |

---

### 1.5 Tier-1 Host Intrinsics Registry

Every intrinsic function uses only `i32` and `i64` WASM parameter/result types (zero floats, zero reference types). Out-buffers use a uniform **status/length convention**:
- Return value `>= 0`: success (often bytes written or newly allocated `u32` handle ID).
- Return value `< 0`: deterministic non-fatal errno (documented per syscall) when recoverable, OR immediate deterministic trap for invariant violations (e.g., `ledger:access_list_violation`, `ledger:reentrancy_blocked`, `vm:fuel_exhausted`).
- Memory OOB pointer from guest always traps deterministically (`reducer:crash`).

#### 1.5.1 Core State, CAS, Sub-Call & Effect Namespace (`importModule: "chronolog"`)

| Function | Signature | Semantics & Gas Charge |
| :--- | :--- | :--- |
| `state_get` | `(key_ptr: i32, key_len: i32, out_ptr: i32, out_cap: i32) -> i32` | Reads canonical CBOR value at `key` in current topic's `chronolog-cas-map/v1`. Checks `accessList.assertRead` (traps `ledger:access_list_violation` if undeclared). Returns `-1` if missing, `-actual_len` if `out_cap < actual_len`, else `actual_len`. Charges `pageReads` + `casBytes`. |
| `state_set` | `(key_ptr: i32, key_len: i32, val_ptr: i32, val_len: i32) -> i32` | Writes canonical CBOR value (validated float-free) to `key` in current topic. Forbidden when `readOnly`. Checks `accessList.assertWrite`. Charges `pageWrites` + `casBytes`. |
| `state_del` | `(key_ptr: i32, key_len: i32) -> i32` | Deletes `key` from current topic. Checks `accessList.assertWrite`. Returns `1` if existed, `0` if absent. |
| `cas_get` | `(hash_ptr: i32, out_ptr: i32, out_cap: i32) -> i32` | Reads verified CAS node in visible partition (enforces Chronolog's `content:undeclared` rule + `MissingDependencyError` if locally absent). |
| `cas_put` | `(in_ptr: i32, in_len: i32, out_hash_ptr: i32) -> i32` | Stages CAS node in current partition; writes 32-byte SHA-256 hash to `out_hash_ptr`. Tracked for storage deposit (§4.5). |
| `subcall` | `(req_ptr: i32, req_len: i32, out_ptr: i32, out_cap: i32) -> i32` | Synchronous atomic cross-topic call within the same partition (§3.5). Enforces reentrancy guard (`ledger:reentrancy_blocked`), access-list attenuation, and linear bucket transfer. |
| `subquery` | `(req_ptr: i32, req_len: i32, out_ptr: i32, out_cap: i32) -> i32` | Synchronous read-only cross-topic query within visible partition (§3.6). |
| `emit_event` | `(slot_ptr: i32, slot_len: i32, gen: i32, payload_ptr: i32, payload_len: i32) -> i32` | Emits deterministic Chronolog effect intention with `ctx.effectId(slot, gen)` (duplicate `(slot, gen)` rejects atomically per `CRDT_CONTRACT.md` §1). |
| `can` | `(cap_ptr: i32, cap_len: i32, actor_ptr: i32, actor_len: i32) -> i32` | Evaluates `$admission` capability grammar (`reader\|writer\|administrator\|publisher\|member\|guardian\|agent\|scope:<name>`). Returns `1` (true) or `0` (false). |
| `revert` | `(code_ptr: i32, code_len: i32, detail_ptr: i32, detail_len: i32) -> !` | Intentionally aborts execution with deterministic rejection `(code, detail)`. Never returns. |

#### 1.5.2 Asset Kernel Namespace (`builtin: "chronolog:asset"`, `importModule: "chronolog_asset"`)

All 256-bit amounts (`U256`) and 32-byte IDs (`AssetId`, `VaultId`, `NftId`) are passed via fixed-width **32-byte little-endian** memory buffers (`ptr: i32` pointing to 32 bytes).

| Function | Signature | Semantics |
| :--- | :--- | :--- |
| `define_asset` | `(def_cbor_ptr: i32, def_cbor_len: i32, out_asset_id_ptr: i32) -> i32` | Registers immutable `chronolog-asset-def/v1` in `$assets`; writes 32-byte `AssetId`. |
| `create_vault` | `(owner_ptr: i32, owner_len: i32, asset_id_ptr: i32, out_vault_id_ptr: i32) -> i32` | Creates persistent empty `Vault` in `$assets`; writes 32-byte `VaultId`. |
| `vault_balance` | `(vault_id_ptr: i32, out_u256_ptr: i32) -> i32` | Writes vault's `U256` balance (or NFT count) to `out_u256_ptr`. Requires vault read access. |
| `vault_withdraw` | `(vault_id_ptr: i32, amount_u256_ptr: i32) -> i32` | Withdraws fungible `amount` from `vault_id`; returns positive `u32` `Bucket` handle. Traps `ledger:insufficient_balance` or `ledger:capability_denied`. |
| `vault_withdraw_nft` | `(vault_id_ptr: i32, nft_ids_cbor_ptr: i32, nft_ids_cbor_len: i32) -> i32` | Withdraws exact set of `NftId`s from NFT vault; returns `Bucket` handle. |
| `vault_deposit` | `(vault_id_ptr: i32, bucket_handle: i32) -> i32` | Consumes `bucket_handle` and credits `vault_id`. Returns `0`. Traps `ledger:invalid_bucket_handle` or `ledger:supply_overflow`. |
| `bucket_split` | `(bucket_handle: i32, amount_u256_ptr: i32, out_pair_ptr: i32) -> i32` | Consumes `bucket_handle`, allocates `(taken_handle: u32, rem_handle: u32)` written as 8 bytes LE to `out_pair_ptr`. |
| `bucket_merge` | `(handle_a: i32, handle_b: i32) -> i32` | Consumes `handle_a` and `handle_b` (same `AssetId`); returns new `u32` merged `Bucket` handle. |
| `bucket_inspect` | `(bucket_handle: i32, out_asset_id_ptr: i32, out_u256_ptr: i32) -> i32` | Non-consuming read of `(AssetId, amount/count)`. |
| `mint` | `(cap_handle: i32, amount_u256_ptr: i32) -> i32` | Checks `MintCap` + `maxSupply`, increments supply, returns new live `Bucket` handle. |
| `burn` | `(cap_handle: i32, bucket_handle: i32) -> i32` | Checks `BurnCap` (or open burn policy), consumes `bucket_handle`, decrements `totalSupply`. |
| `freeze` | `(cap_handle: i32, target_id_ptr: i32, is_global: i32, frozen: i32) -> i32` | Checks `FreezeCap`, toggles freeze flag on a `VaultId` (`is_global=0`) or `AssetId` (`is_global=1`). |
| `recall` | `(cap_handle: i32, vault_id_ptr: i32, amount_u256_ptr: i32) -> i32` | Checks `RecallCap`, forcibly withdraws from `vault_id` (even if frozen) into a returned `Bucket` handle. |
| `cap_acquire` | `(asset_id_ptr: i32, cap_kind: i32) -> i32` | Acquires ephemeral `Cap` handle (`1=Mint, 2=Burn, 3=Freeze, 4=Recall`) if caller satisfies `$assets` capability predicate. |
| `cap_drop` | `(cap_handle: i32) -> i32` | Explicitly drops a `Cap` handle before frame exit. |

#### 1.5.3 Exact 256-Bit & Fixed-Point Math Namespace (`builtin: "chronolog:math256"`, `importModule: "chronolog_math256"`)

Implemented in Tier-1 pure JavaScript `BigInt` / limb arithmetic (zero floating-point anywhere, bit-identical across all JS engines). All 256-bit operands are 32-byte little-endian (`U256` unsigned `[0, 2^256 - 1]`; `I256` two's complement `[-2^255, 2^255 - 1]`; `Dec18` signed/unsigned fixed-point scaled by `10^18`).

Return code for checked functions: `0` = success; `-1` = overflow/underflow; `-2` = division by zero.

| Function | Signature | Semantics |
| :--- | :--- | :--- |
| `u256_add_checked` / `u256_sub_checked` / `u256_mul_checked` | `(a_ptr: i32, b_ptr: i32, out_ptr: i32) -> i32` | Exact checked arithmetic; writes 32-byte result on `0`, leaves `out_ptr` untouched on `-1`. |
| `u256_add_sat` / `u256_sub_sat` | `(a_ptr: i32, b_ptr: i32, out_ptr: i32) -> i32` | Saturating at `2^256 - 1` / `0`; always returns `0`. |
| `u256_div_rem` | `(a_ptr: i32, b_ptr: i32, q_ptr: i32, r_ptr: i32) -> i32` | Euclidean quotient & remainder; returns `-2` if `b == 0`. |
| `u256_mul_div_floor` / `u256_mul_div_ceil` | `(a_ptr: i32, b_ptr: i32, c_ptr: i32, out_ptr: i32) -> i32` | Exact full 512-bit intermediate `floor((a * b) / c)` or `ceil((a * b) / c)` checked to fit in `U256`. Essential for DeFi AMM, fee splits, and EIP-1559 math without overflow! |
| `u256_cmp` | `(a_ptr: i32, b_ptr: i32) -> i32` | Returns `-1` (`a < b`), `0` (`a == b`), or `1` (`a > b`). |
| `u256_isqrt` | `(a_ptr: i32, out_ptr: i32) -> i32` | Exact integer `floor(sqrt(a))`. |
| `i256_add_checked` / `i256_sub_checked` / `i256_mul_checked` / `i256_div_trunc` | `(a_ptr: i32, b_ptr: i32, out_ptr: i32) -> i32` | Signed two's-complement 256-bit checked ops (`I256::MIN / -1` returns `-1` overflow). |
| `dec18_mul_floor` / `dec18_mul_ceil` / `dec18_div_floor` / `dec18_div_ceil` | `(a_ptr: i32, b_ptr: i32, out_ptr: i32) -> i32` | Exact `Dec18` fixed-point multiply/divide with 512-bit intermediate scaled by `10^18`. |

#### 1.5.4 Post-Quantum Cryptography Namespace (`builtin: "chronolog:crypto"`, `importModule: "chronolog_crypto"`)

Strictly post-quantum. Zero elliptic-curve syscalls (`P-256`, `secp256k1`, `Ed25519` are **excluded** from `chronolog-wasm/v2`).

| Function | Signature | Semantics & Usage Counter |
| :--- | :--- | :--- |
| `sha256` | `(in_ptr: i32, in_len: i32, out_ptr: i32) -> i32` | SHA-256 digest (`32` bytes). Charges `bytesHashed += in_len`. |
| `blake3` | `(in_ptr: i32, in_len: i32, out_ptr: i32) -> i32` | Pure Tier-1 BLAKE3-256 digest (`32` bytes). Charges `bytesHashed += in_len`. |
| `hmac_sha256` | `(key_ptr: i32, key_len: i32, msg_ptr: i32, msg_len: i32, out_ptr: i32) -> i32` | RFC 2104 HMAC-SHA-256 (`32` bytes). Charges `bytesHashed += key_len + msg_len + 128`. |
| `verify_mldsa65` | `(pk_ptr: i32, pk_len: i32, msg_ptr: i32, msg_len: i32, sig_ptr: i32, sig_len: i32) -> i32` | Delegates directly to `@chronolog/protocol`'s `verifyMLDSA65Sync` (FIPS 204, exact `pk_len == 1952`, `sig_len == 3309`, context `chronolog/ML-DSA-65/v1`). Returns `1` (valid) or `0` (invalid). Charges `sigVerifies += 1` + `bytesHashed += msg_len`. |

#### 1.5.5 Merkle Proof Namespace (`builtin: "chronolog:merkle"`, `importModule: "chronolog_merkle"`)

| Function | Signature | Semantics & Usage Counter |
| :--- | :--- | :--- |
| `verify_state_proof` | `(root_ptr: i32, proof_cbor_ptr: i32, proof_cbor_len: i32, out_leaf_ptr: i32, out_leaf_cap: i32) -> i32` | Verifies a canonical `chronolog-state-proof/v1` (Spec 04 / UP-2) against the 32-byte `root_ptr` (`partitionRoot` or `stateRoot`). Returns leaf byte length (`>= 0`) for valid inclusion, `0` for verified non-inclusion (distinguished by proof header tag), or `-1` (`mesh:invalid_state_proof`). Charges `merkleProofSteps` + `bytesHashed`. |
| `hash_domain` | `(dom_ptr: i32, dom_len: i32, payload_ptr: i32, payload_len: i32, out_ptr: i32) -> i32` | Computes Chronolog canonical `hashDomain(domain, payload)` (`32` bytes). Charges `bytesHashed += dom_len + payload_len`. |

#### 1.5.6 Post-Quantum STARK Verifier Namespace (`builtin: "chronolog:zk"`, `importModule: "chronolog_zk"`)

| Function | Signature | Semantics & Usage Counter |
| :--- | :--- | :--- |
| `verify_stark` | `(vk_hash_ptr: i32, pub_inputs_ptr: i32, pub_inputs_len: i32, proof_ptr: i32, proof_len: i32) -> i32` | Loads pinned `chronolog-stark-vk/v1` from CAS (`vk_hash_ptr`, 32 bytes; triggers `MissingDependencyError` if absent), binds `pub_inputs` under `chronolog-ledger/stark-pub/v1`, and invokes the Spec 05 Tier-1 deterministic Plonky3+WHIR STARK verifier WASM module. Returns `1` (valid), `-1` (`zk:invalid_proof`), `-2` (`zk:unsupported_vk`), or `-3` (`zk:public_input_mismatch`). Charges `starkVerifies += 1` + proof verification gas proportional to `vk.securityProfile` and `proof_len`. |

---

## 2. Chronolog Asset Kernel (`$assets`, `chronolog-asset-def/v1`)

### 2.1 Design Principles: Language-Agnostic Linear Resources

Traditional account-model blockchains (EVM ERC-20) store balances in arbitrary contract maps, making double-spend bugs, approval exploits, and missing balance checks a recurring failure mode. Conversely, Move and Radix Scrypto tie linear asset safety to a single custom language.

The **Chronolog Asset Kernel** decouples linear resource safety from any specific language by embedding **Vaults**, **Buckets**, and **Capabilities** directly into the deterministic transaction execution frame:

- **One Conservation Core:** Every balance mutation passes through the kernel's checked `U256` / NFT-set transitions. No contract—whether compiled from Lean 4 `CTIR`, Rust `chronolog-wasm/v2`, or QuickJS-NG—can forge, duplicate, overflow, or silently discard an asset.
- **Persistent vs. Ephemeral:** Value at rest lives in persistent on-log **`Vault`** containers indexed in `$assets`. Value in motion inside a transaction lives in ephemeral linear **`Bucket`** handles allocated per transaction frame.
- **Zero Dangling Value:** Every live `Bucket` MUST be consumed (`deposit`, `burn`, `split`, `merge`, or transferred to another frame that consumes it) before the top-level transaction completes, or the entire transaction aborts with **`ledger:unconsumed_bucket`**.

### 2.2 Canonical Identifiers, Schemas & `$assets` State Layout

#### 2.2.1 Deterministic `AssetId`

```text
AssetId = hashDomain('chronolog-ledger/asset/v1', cbor([originLogId, creator, salt]))
```

- `originLogId`: `bstr(32)` — canonical `logId` where the asset was minted/originated (guarantees global cross-log uniqueness across the Chronolog mesh).
- `creator`: `bstr(32)` — `sha256(authorPubkey)` or topic address bytes (`hashDomain('chronolog-ledger/asset/v1', cbor(['topic', topicName]))`) of the creator.
- `salt`: `bstr(1..64)` — caller-supplied deterministic uniqueness salt.

#### 2.2.2 `chronolog-asset-def/v1` Canonical CAS Record

```ts
export type AssetCapabilityRule =
  | { readonly kind: 'none' }                                     // Permanently disabled (e.g. fixed-supply coin)
  | { readonly kind: 'actor'; readonly actorId: Uint8Array }      // Specific ML-DSA-65 pubkey hash
  | { readonly kind: 'topic'; readonly topic: string }            // Authorized controlling contract topic (e.g. '$staking', 'bridge')
  | { readonly kind: 'admission_scope'; readonly scope: string }  // Checked via $admission `scope:<name>`
  | { readonly kind: 'public' }                                   // Allowed for any caller (valid ONLY for `burn`)

export interface ChronologAssetDefV1 {
  readonly format: 'chronolog-asset-def/v1'
  readonly v: 1
  readonly assetId: Uint8Array                // bstr(32), verified equal to derivation formula
  readonly originLogId: Uint8Array            // bstr(32)
  readonly creator: Uint8Array                // bstr(32)
  readonly salt: Uint8Array                   // bstr(1..64)
  readonly kind: 'fungible' | 'non-fungible'
  readonly symbol: string                     // 1..16 ASCII uppercase/digit chars
  readonly name: string                       // 1..64 UTF-8 chars
  readonly decimals: number                   // 0..18 for fungible; MUST be 0 for non-fungible
  /** Immutable upper bound on totalSupply (null = uncapped, still bounded by U256::MAX). */
  readonly maxSupply: Uint8Array | null       // bstr(32) LE U256 or null
  readonly capabilities: {
    readonly mint: AssetCapabilityRule
    readonly burn: AssetCapabilityRule
    readonly freeze: AssetCapabilityRule
    readonly recall: AssetCapabilityRule
  }
  /** Optional CAS ref to immutable metadata document. */
  readonly metadataRef: string | null
}
```

#### 2.2.3 `$assets` Control Topic Layout & Partition Rules

In the `public` partition, the reserved `$assets` topic is backed by `chronolog-cas-map/v1` sub-maps:

```ts
export interface AssetsTopicState {
  /** AssetId (32B) -> CAS ref (`cas:sha256-...`) of immutable `chronolog-asset-def/v1`. */
  readonly defs: CasMapRef<Uint8Array, string>
  /** AssetId (32B) -> { totalSupply: U256, totalBurned: U256, frozenGlobal: boolean }. */
  readonly supplies: CasMapRef<Uint8Array, AssetSupplyState>
  /** VaultId (32B) -> persistent VaultRecord. */
  readonly vaults: CasMapRef<Uint8Array, VaultRecord>
  /** For NFT assets: (AssetId || NftId) -> current owning VaultId (enforces global NFT uniqueness). */
  readonly nftIndex: CasMapRef<Uint8Array, Uint8Array>
}

export type VaultOwner =
  | { readonly kind: 'actor'; readonly actorId: Uint8Array } // Owned by an external signer (tx.authorId)
  | { readonly kind: 'topic'; readonly topic: string }       // Owned by a contract topic (accessible only inside that topic's frame)
  | { readonly kind: 'system'; readonly module: '$fees' | '$staking' | '$l2' } // Kernel-reserved escrow/pool vault

export interface VaultRecord {
  readonly vaultId: Uint8Array       // bstr(32)
  readonly assetId: Uint8Array       // bstr(32)
  readonly owner: VaultOwner
  readonly kind: 'fungible' | 'non-fungible'
  /** For fungible: exact U256 balance (32B LE). For non-fungible: U256 count of owned NFTs. */
  readonly balance: Uint8Array
  /** For non-fungible: root of `chronolog-cas-map/v1` mapping NftId (32B) -> true. Null for fungible. */
  readonly nftSetRef: string | null
  readonly frozen: boolean
}
```

**Deterministic `VaultId` Derivation:**
- **Canonical Actor Vault** (one default vault per `(actorId, assetId)`):
  `hashDomain('chronolog-ledger/asset/v1', cbor(['actor-vault', logId, actorId, assetId]))`
- **Explicit / Contract Vault** (created via `create_vault`):
  `hashDomain('chronolog-ledger/asset/v1', cbor(['vault', logId, opId, txVaultSeq]))` where `txVaultSeq` is a monotonically increasing `u32` counter within the transaction.

**Private Encrypted Key Groups & Partition Isolation:**
On `privateLog: true`, public `$assets` resides strictly in the `public` partition (mutated only by `visibility: 'public'` ops). Private encrypted key groups MAY maintain isolated group-local assets in `chronolog.assets.<group>` using the exact same Asset Kernel state machine, subject to Chronolog's two-way partition invariant (`settlement:cross_partition_write` forbids a private op from mutating public `$assets` directly). Moving value between a private side log/group and public `$assets` uses Spec 05's PQ STARK shielded note proofs (`chronolog-shielded-note/v1`).

#### 2.2.4 Ephemeral Transaction Handles (`Bucket` & `Cap`)

Within a single transaction execution frame (`AssetKernelFrame`), the kernel maintains two in-memory tables (never persisted to CAS):

```ts
interface LiveBucket {
  readonly handleId: number          // Monotonic u32 >= 1; NEVER reused within a tx
  readonly assetId: Uint8Array       // bstr(32)
  readonly kind: 'fungible' | 'non-fungible'
  readonly amount: bigint            // Exact U256 (> 0n for fungible; == nftIds.size for NFT)
  readonly nftIds: ReadonlySet<string> | null // 64-hex NftIds for non-fungible
  ownerFrameId: number               // Currently owning call frame (0 = top-level)
  consumed: boolean                  // Write-once latch: false -> true
}

type CapKind = 'mint' | 'burn' | 'freeze' | 'recall'

interface LiveCap {
  readonly handleId: number          // Monotonic u32 >= 1 (separate namespace from Bucket handles)
  readonly assetId: Uint8Array       // bstr(32)
  readonly capKind: CapKind
  readonly maxAmount: bigint | null  // Optional attenuation bound
  ownerFrameId: number
  consumed: boolean
}
```

> **Non-Empty Bucket Invariant:** Every live `Bucket` MUST hold strictly positive value (`amount > 0n` for fungible, `nftIds.size > 0` for non-fungible). Attempting to withdraw, mint, or split `0` deterministically rejects with `ledger:insufficient_balance` (or `ledger:invalid_bucket_handle` for empty NFT sets).

---

### 2.3 Formal State Transition Laws

Let $\Sigma = (\text{defs}, \text{supplies}, \text{vaults}, \text{nftIndex})$ be persistent `$assets` state and $\Lambda = (\text{liveBuckets}, \text{liveCaps}, \text{nextBucketId}, \text{nextCapId})$ be the transaction's ephemeral handle state, with current frame $f$ and caller identity $c = (\text{currentTopic}, \text{tx.authorId})$.

1. **`define_asset(def)`:**
   - **Preconditions:** `def.assetId == hashDomain('chronolog-ledger/asset/v1', cbor([logId, creator, salt]))`; `def.assetId ∉ defs`; `def.decimals <= 18` (`0` if NFT); `accessList` permits write to `$assets/defs/<assetId>` and `$assets/supplies/<assetId>`.
   - **Postconditions:** Stores `chronolog-asset-def/v1` in CAS, sets `defs[assetId] = ref`, sets `supplies[assetId] = { totalSupply: 0, totalBurned: 0, frozenGlobal: false }`.

2. **`create_vault(owner, assetId)`:**
   - **Preconditions:** `assetId ∈ defs`; `owner` is valid (`actor` or `currentTopic`); `accessList` permits write to `$assets/vaults/<vaultId>`.
   - **Postconditions:** Allocates deterministic `vaultId`, inserts empty unfrozen `VaultRecord` with `balance = 0`.

3. **`withdraw(vaultId, amount)`** (fungible) / **`withdraw_nft(vaultId, nftIds)`** (NFT):
   - **Preconditions:**
     - `v = vaults[vaultId]` exists; `accessList.assertVaultWrite(vaultId)`.
     - Authorization: `(v.owner.kind === 'topic' && v.owner.topic === currentTopic)` OR `(v.owner.kind === 'actor' && v.owner.actorId === tx.authorId && f === 0)` (an actor's vault may only be withdrawn directly at the top-level frame or via explicit signed transfer, never hijacked by an arbitrary sub-callee!).
     - `!v.frozen && !supplies[v.assetId].frozenGlobal` (else `ledger:capability_denied`).
     - Fungible: `amount > 0` and `v.balance >= amount` (else `ledger:insufficient_balance`).
     - NFT: `nftIds` non-empty, unique, and every `id ∈ v.nftSet` (else `ledger:insufficient_balance`).
   - **Postconditions:**
     - `v.balance' = v.balance - amount` (and removes `nftIds` from `v.nftSet` and `nftIndex`).
     - Allocates `h = nextBucketId++`, inserts `LiveBucket(h, v.assetId, amount/nftIds, ownerFrameId = f, consumed = false)` into `liveBuckets`. Returns `h`.

4. **`deposit(vaultId, h)`:**
   - **Preconditions:**
     - `b = liveBuckets[h]` exists, `!b.consumed`, `b.ownerFrameId === f` (else `ledger:invalid_bucket_handle`).
     - `v = vaults[vaultId]` exists, `v.assetId === b.assetId`, `!v.frozen && !supplies[v.assetId].frozenGlobal` (else `ledger:capability_denied`).
     - `accessList.assertVaultWrite(vaultId)`.
     - Checked `U256`: `v.balance + b.amount <= U256_MAX` (else `ledger:supply_overflow`).
   - **Postconditions:**
     - Marks `b.consumed = true` and removes `h` from `liveBuckets`.
     - `v.balance' = v.balance + b.amount` (and inserts `b.nftIds` into `v.nftSet` and `nftIndex[assetId||id] = vaultId`).

5. **`split(h, amount)`** (strictly linear consumption):
   - **Preconditions:** `b = liveBuckets[h]` exists, `!b.consumed`, `b.ownerFrameId === f` (else `ledger:invalid_bucket_handle`); `0 < amount < b.amount` (else `ledger:insufficient_balance`).
   - **Postconditions:**
     - Marks `b.consumed = true` and removes `h` from `liveBuckets`.
     - Allocates `h1 = nextBucketId++` with `amount` and `h2 = nextBucketId++` with `b.amount - amount`, both owned by `f`. Returns `(h1, h2)`.
     - *(Conservation check: `amount + (b.amount - amount) == b.amount` identically.)*

6. **`merge(hA, hB)`:**
   - **Preconditions:** `hA !== hB`; both `bA, bB` exist in `liveBuckets`, `!consumed`, `ownerFrameId === f` (else `ledger:invalid_bucket_handle`); `bA.assetId === bB.assetId`; `bA.amount + bB.amount <= U256_MAX` (else `ledger:supply_overflow`).
   - **Postconditions:**
     - Marks `bA.consumed = true`, `bB.consumed = true`, removes both from `liveBuckets`.
     - Allocates `hM = nextBucketId++` with `bA.amount + bB.amount` (or disjoint union of `nftIds`), owned by `f`. Returns `hM`.

7. **`mint(capH, amount | nftIds)`:**
   - **Preconditions:** `cap = liveCaps[capH]` valid, `!cap.consumed`, `cap.ownerFrameId === f`, `cap.capKind === 'mint'` (else `ledger:capability_denied`); `amount > 0`; if `cap.maxAmount !== null`, `amount <= cap.maxAmount`; `s = supplies[cap.assetId]`; `s.totalSupply + amount <= min(def.maxSupply ?? U256_MAX, U256_MAX)` (else `ledger:supply_overflow`); for NFTs, every `id ∉ nftIndex` (else `ledger:supply_overflow`); `accessList` permits write to `$assets/supplies/<assetId>`.
   - **Postconditions:** `s.totalSupply' = s.totalSupply + amount`; allocates fresh `LiveBucket` `h` owned by `f`; returns `h`.

8. **`burn(capH, bucketH)`:**
   - **Preconditions:** `b = liveBuckets[bucketH]` valid, `!b.consumed`, `b.ownerFrameId === f` (else `ledger:invalid_bucket_handle`). Either `def.capabilities.burn.kind === 'public'` (with `capH == 0`), OR `cap = liveCaps[capH]` valid with `cap.capKind === 'burn'` and `cap.assetId === b.assetId` (else `ledger:capability_denied`). `accessList` permits write to `$assets/supplies/<assetId>`.
   - **Postconditions:** Marks `b.consumed = true`, removes `bucketH` from `liveBuckets`; `s.totalSupply' = s.totalSupply - b.amount`; `s.totalBurned' = s.totalBurned + b.amount` (checked `U256`).

9. **`freeze(capH, targetId, isGlobal, frozen)` & `recall(capH, vaultId, amount)`:**
   - Require valid `FreezeCap` / `RecallCap` matching `assetId` (`ledger:capability_denied`) and declared write access. `recall` bypasses `v.frozen` and `v.owner`, decrementing `v.balance` and returning a live `Bucket` owned by `f`.

10. **`inspect(bucketH)`:**
    - Requires `b = liveBuckets[bucketH]` valid, `!b.consumed`, `b.ownerFrameId === f` (else `ledger:invalid_bucket_handle`). Read-only; returns `(b.assetId, b.amount)`.

---

### 2.4 Mandatory End-of-Transaction Linear Check (`ledger:unconsumed_bucket`)

The Asset Kernel enforces two mandatory linear exit barriers:

1. **Sub-Call Frame Exit Barrier:** When sub-call frame `f > 0` returns `V2ReduceResponse { ok: true, returnedBuckets }`:
   - Every handle `h ∈ returnedBuckets` MUST exist in `liveBuckets`, be unconsumed, and have `ownerFrameId === f` (else abort with `ledger:invalid_bucket_handle`).
   - Ownership of each `h ∈ returnedBuckets` is atomically reassigned to `parentFrameId`.
   - If **any** bucket remains in `liveBuckets` with `ownerFrameId === f` after this transfer → **immediately abort with `ledger:unconsumed_bucket`**.

2. **Top-Level Transaction Exit Barrier:** When top-level frame `f === 0` returns `V2ReduceResponse { ok: true }`:
   - `returnedBuckets` MUST be empty (`length === 0`, else abort with `ledger:unconsumed_bucket`).
   - Execute:
     ```ts
     if (assetFrame.liveBuckets.size > 0) {
       throw new LedgerAbortError('ledger:unconsumed_bucket', {
         remainingHandles: [...assetFrame.liveBuckets.keys()],
       })
     }
     ```
   - On `ledger:unconsumed_bucket`, the kernel **deterministically aborts** and rewinds `LiveExecutionPartition` to the pre-execution savepoint: **all topic writes, all `$assets` vault/supply mutations, all staged CAS puts, and all emitted effects are rolled back atomically**. Only the gas fee settlement (§4.3) and nonce increment commit.

---

### 2.5 Universal Multi-Runtime Accessibility

| Runtime | Compile-Time Linear Discipline | Kernel Runtime Enforcement | Permitted Asset Capabilities |
| :--- | :--- | :--- | :--- |
| **Lean 4 Total eDSL (`CTIR`, Spec 01)** | Linear `Bucket` type in `CTIR` + machine-checked conservation proof verified on-log by `nanoda-lean4.wasm`. | Full `chronolog:asset` kernel check (`liveBuckets.size === 0`). | All (`define`, `withdraw`, `deposit`, `split`, `merge`, `mint`, `burn`, `freeze`, `recall`). |
| **`no_std` Safe Rust (`chronolog-wasm/v2`)** | Linear `#[must_use] pub struct Bucket(u32)` (no `Copy`/`Clone`; moves by value into `deposit`/`burn`/`subcall`). | Full `chronolog:asset` kernel check (`liveBuckets.size === 0`). | All (subject to `$assets` capability rules & `accessList`). |
| **QuickJS-NG App Topics (`esm-quickjs`)** | Dynamic JS handles (`chronolog:asset` builtin wrapper over opaque frozen `{ __bucketHandle: n }` objects). | Identical kernel `AssetKernelFrame` & `ledger:unconsumed_bucket` barrier. | **Restricted:** Read-only (`vaultBalance`, `inspect`) everywhere; `withdraw`/`deposit`/`split`/`merge` **ONLY** inside a settled partition when explicitly granted in `$reducers` `builtins: ['chronolog:asset']`. `mint`/`burn`/`freeze`/`recall` of `$seals`-protected constitutional assets are **denied** to QuickJS topics unless the asset's `chronolog-asset-def/v1` explicitly names that topic. |

---

## 3. Explicit State Access Lists, Atomic Sub-Calls & Reentrancy Protection

### 3.1 Access List Data Model & Canonical Encoding

Every ledger transaction targeting a settled partition MUST carry a signed `accessList` inside its canonical operation payload:

```ts
export type AccessKeyPath = readonly (string | Uint8Array)[]

export interface StateAccessEntry {
  /** Target topic inside the operation's partition (e.g. '$assets', 'dex', 'escrow'). */
  readonly topic: string
  /**
   * Canonical key path within the topic's `chronolog-cas-map/v1` state tree.
   * For `$assets`:
   *   - ['defs', assetIdBytes]
   *   - ['supplies', assetIdBytes]
   *   - ['vaults', vaultIdBytes]
   *   - ['nftIndex', concat(assetIdBytes, nftIdBytes)]
   * For contract topics:
   *   - [keyBytes] (exact map key in `chronolog-cas-map/v1`)
   */
  readonly key: AccessKeyPath
}

export interface TransactionAccessList {
  /** Strictly sorted, deduplicated list of state keys the transaction may read. */
  readonly readKeys: readonly StateAccessEntry[]
  /**
   * Strictly sorted, deduplicated list of state keys the transaction may mutate.
   * Every entry in `writeKeys` implicitly grants read permission to the same key.
   */
  readonly writeKeys: readonly StateAccessEntry[]
  /** Upper bound on new CAS blobs staged via `cas_put` during this transaction. */
  readonly maxNewCasNodes: number
}
```

**Canonical Sorting Rule:** Entries are sorted lexicographically by `(utf8(topic), key.length, key[0], key[1], ...)`. Unsorted or duplicate entries fail pre-execution validation (`vm:invalid_output` / rejected at `precheckOp`).

**Implicit System Keys:** The kernel automatically appends (and accounts for in conflict detection) the transaction's mandatory fee/nonce keys:
- `write`: `$fees/nonces/<tx.authorId>`, `$assets/vaults/<tx.fee.feeVaultId>`, `$assets/vaults/<$fees.validatorFeePool>`, `$assets/vaults/<$fees.treasuryVaultId>`, `$assets/vaults/<$fees.storageEscrowVaultId>`, `$assets/supplies/<$fees.feeAssetId>` (when `burnBps > 0`).
- `read`: `$fees/policy`, `$fees/currentBaseFee`, `$reducers/topics/<targetTopic>`, `$admission` (if `can()` is invoked).

To avoid creating a false global bottleneck across parallel transactions that all pay fees into the same protocol pools, **additive fee-pool credits and supply burns are aggregated commutatively at end-of-block** (§3.3)!

### 3.2 Strict Runtime Enforcement (`ledger:access_list_violation`)

Before any state read, state write, vault inspection, or vault mutation occurs—whether in the top-level frame or any nested `subcall`/`subquery`—the `WasmAccessListEnforcer` verifies membership in the transaction's resolved `readSet` / `writeSet`:

1. Read of key `k` where `k ∉ (readSet ∪ writeSet)` → **immediate deterministic trap: `ledger:access_list_violation`**.
2. Write of key `k` where `k ∉ writeSet` → **immediate deterministic trap: `ledger:access_list_violation`**.
3. `cas_put` count exceeding `maxNewCasNodes` → **immediate deterministic trap: `ledger:access_list_violation`**.
4. **Access List Gas Charge:** Declaring keys in `accessList` incurs an upfront per-key gas cost (`gasWeights.accessListReadKey` / `gasWeights.accessListWriteKey`, §4.1) so adversaries cannot pad giant dummy access lists to stall the parallel scheduler.

### 3.3 Deterministic Parallel Execution & Commutative Fee Aggregation

Given a settled batch of $N$ transactions $T = [tx_0, tx_1, \dots, tx_{N-1}]$ in canonical settlement order:

1. **Pre-Execution Conflict Graph Construction:**
   For each $tx_i$, let $R_i$ and $W_i$ be its declared application/vault read and write sets (excluding the end-of-block commutative fee-pool accumulators `validatorFeePool`, `treasuryVaultId`, `storageEscrowVaultId`, and `feeAssetId` burn counter, which are aggregated in canonical index order after parallel wave completion).
   Add a directed dependency edge $tx_i \to tx_j$ ($i < j$) iff:
   $$(W_i \cap W_j \neq \emptyset) \;\lor\; (W_i \cap R_j \neq \emptyset) \;\lor\; (R_i \cap W_j \neq \emptyset)$$
   *(Note: Two transactions from the same `authorId` always conflict on `$fees/nonces/<authorId>` and `$assets/vaults/<feeVaultId>`, guaranteeing strict nonce serialization per account.)*

2. **Deterministic Wave Execution:**
   - Transactions with in-degree `0` in the conflict DAG form an independent wave and MAY execute concurrently on separate worker threads against the identical pre-wave immutable partition snapshot.
   - Each transaction produces an isolated `(stateWrites, vaultDeltas, feeAccumulators, usageVector, receipt)` tuple.
   - Wave commits apply deltas in ascending canonical index order $i = 0, 1, \dots, N-1$, then apply commutative fee-pool credits and fee burns in ascending index order.
   - **Equivalence Guarantee:** Because `WasmAccessListEnforcer` forbids any undeclared read or write (`ledger:access_list_violation`), a parallel execution wave is mathematically guaranteed to produce the **exact same `partitionRoot`, `stateRoot`, `executionState`, `UsageVector`, and receipts** as strict sequential execution `0..N-1`.

### 3.4 Minimal Merkle Witness Extraction

Because $R_i \cup W_i$ is exact and complete for every transaction in a settled batch, the full node extracts a single minimal multiproof `chronolog-state-proof/v1` (Spec 04 / UP-2) containing only:
- The Merkle sibling paths from the pre-batch `partitionRoot` to every key in $\bigcup_i (R_i \cup W_i)$, and
- The CAS blobs referenced by `declaredContent` / `chronolog-wasm-manifest/v2` of invoked contracts.

A stateless light client or Spec 05 PQ STARK prover can therefore replay the entire settled batch and verify the exact transition `prevPartitionRoot -> nextPartitionRoot` using **only** the batch transactions and this minimal witness—zero full-state database required.

### 3.5 Synchronous Atomic Cross-Topic / Cross-Contract Sub-Calls

Within a single partition, a `chronolog-wasm/v2` contract may synchronously invoke another contract topic via `chronolog.subcall`:

```ts
interface V2SubcallRequest {
  readonly targetTopic: string               // Must reside in the SAME consensus & encryption partition
  readonly method: string                    // Target command name
  readonly arguments: CborValue              // Canonical CBOR arguments (float-free)
  readonly transferBuckets: readonly number[] // Live Bucket handles owned by callerFrame -> transferred to calleeFrame
  readonly transferCaps: readonly number[]    // Live Cap handles owned by callerFrame -> transferred to calleeFrame
  /** Optional narrowed subset of caller's accessList (cannot widen beyond tx.accessList). */
  readonly delegatedAccessList?: TransactionAccessList
}
```

**Sub-Call Execution Invariants:**
1. **Same-Partition Boundary:** If `targetTopic` belongs to a different consensus partition or encryption group, immediately trap with **`settlement:cross_partition_write`**.
2. **Sub-Call Depth Limit:** Maximum cross-contract call stack depth is **`MAX_SUBCALL_DEPTH = 16`** (independent of intra-module `WASM_MAX_CALL_DEPTH = 1024`). Exceeding depth 16 traps deterministically with **`vm:stack_exhausted`**.
3. **Linear Handle Transfer:** For every `h ∈ transferBuckets`, the kernel verifies `h ∈ liveBuckets && !h.consumed && h.ownerFrameId === callerFrameId` (else `ledger:invalid_bucket_handle`), then atomically sets `h.ownerFrameId = calleeFrameId`. The caller loses all authority over `h` unless the callee explicitly returns it (or a derived bucket) in `V2ReduceResponse.returnedBuckets`.
4. **Shared Budget & Access Attenuation:** The callee executes in a fresh `WebAssembly.Instance` sharing the transaction's single `FuelMeter` and `LiveExecutionPartition`. Its effective access list is `callerAccessList ∩ (delegatedAccessList ?? callerAccessList)`.
5. **All-or-Nothing Atomicity:** If a callee returns `{ ok: false, code }`, invokes `revert()`, traps, or leaks a bucket (`ledger:unconsumed_bucket`), the failure **propagates immediately and aborts the entire enclosing transaction** (rolling back all state, vault, and effect mutations across all frames). This eliminates partial-revert state-desync bugs and keeps formal verification tractable.

### 3.6 ABI-Level Call-Stack Reentrancy Guard (`ledger:reentrancy_blocked`)

The VM maintains a per-transaction `CallStackGuard`:

```ts
interface CallStackGuard {
  /** Active mutable contract topics on the current call stack (depth <= 16). */
  readonly activeMutableTopics: Set<string>
  /** Ordered frame stack for diagnostics and handle ownership. */
  readonly frames: { readonly frameId: number; readonly topic: string; readonly readOnly: boolean }[]
}
```

**Reentrancy Rules:**
1. **Mutable Reentrancy (Strictly Forbidden):** Whenever `subcall` targets `targetTopic`:
   - If `activeMutableTopics.has(targetTopic)` → **immediately abort with `ledger:reentrancy_blocked`**.
   - This prevents both **direct reentrancy** (`A → A`) and **cross-contract mutable reentrancy** (`A → B → A`) at the VM ABI level without requiring developers to hand-roll mutex locks.
2. **Read-Only Reentrancy (Blocked by Default, Explicit Manifest Opt-In):** Whenever `subquery` targets `targetTopic`:
   - If `activeMutableTopics.has(targetTopic)`:
     - Check whether `method` is explicitly listed in `targetTopic`'s `chronolog-wasm-manifest/v2.allowReadOnlyReentrancyQueries`.
     - If **not listed** (default) → **immediately abort with `ledger:reentrancy_blocked`**. This prevents Curve/Balancer-class read-only reentrancy attacks where `B` queries `A`'s half-mutated pool state during a callback.
     - If **explicitly listed**, the read-only query executes against the current working state with `readOnly = true` (cannot mutate state or acquire mutable capabilities) and is audited as an explicit invariant obligation in Spec 01.

---

## 4. Economic Gas, EIP-1559 Fee Market & Storage Economics (`$fees`, `chronolog-fee-policy/v1`)

### 4.1 Deterministic `UsageVector` → Canonical Integer `Gas` Mapping

Chronolog's `FuelMeter` (`@chronolog/materializer`) and `CostSchedule` (`@chronolog/kernel`) track exact deterministic resource counters (`UsageVector`). `chronolog-ledger` maps these counters—plus ledger-intrinsic counters—directly to canonical unsigned 64-bit integer **`Gas`** with **zero floating-point operations**:

#### 4.1.1 `LedgerUsageVector` & Default Gas Weight Schedule

| Counter | Source | Default `gasWeight` | Notes |
| :--- | :--- | :---: | :--- |
| `wasmOps` | Instrumented WASM weighted ops (`base=1, branch=2, memory=3, call=8`) | `1` | 1:1 parity with `CostSchedule.weights.wasmOps`. |
| `jsTicks` | QuickJS-NG interrupt ticks (for hybrid/eventual topics) | `4` | Matches `DEFAULT_COST_SCHEDULE`. |
| `sqlSteps` | SQLite-CAS VM steps | `2` | Matches `DEFAULT_COST_SCHEDULE`. |
| `pageReads` | `chronolog-cas-map/v1` / SQLite page reads | `64` | Charged per traversed trie node / page. |
| `pageWrites` | `chronolog-cas-map/v1` / SQLite dirty page writes | `512` | Charged per mutated trie node / page. |
| `casBytes` | Bytes read from or written to CAS / state values | `1` | Per byte. |
| `bytesHashed` | Bytes hashed by `sha256`, `blake3`, `hmac_sha256`, `hash_domain` | `1` | Per byte (minimum 64 B per call). |
| `sigVerifies` | ML-DSA-65 signature verifications (`verify_mldsa65`) | `4_500` | Reflects FIPS 204 verification cost. |
| `assetOps` | `chronolog:asset` kernel syscalls (`withdraw`, `deposit`, `split`, `merge`, `mint`, `burn`, `create_vault`) | `250` | Per syscall (plus underlying `pageReads`/`pageWrites`). |
| `math256Ops` | `chronolog:math256` syscalls (`u256_*`, `i256_*`, `dec18_*`) | `15` (`30` for `mul_div`/`isqrt`) | Fixed deterministic cost per limb operation. |
| `merkleProofSteps` | `chronolog:merkle` `verify_state_proof` hash steps | `120` | Per Merkle level verified + `bytesHashed`. |
| `starkVerifies` | `chronolog:zk` `verify_stark` calls | `250_000` (base) + `proofBytes * 4` | Parameterized per `vk.securityProfile` (Spec 05). |
| `subcalls` | Cross-topic `subcall` / `subquery` frame transitions | `1_000` | Covers fresh WASM instantiation & guard setup. |
| `accessListReads` | Declared entries in `accessList.readKeys` | `200` | Charged upfront before contract execution. |
| `accessListWrites` | Declared entries in `accessList.writeKeys` | `600` | Charged upfront before contract execution. |
| `txBaseGas` | Flat transaction overhead (CBOR decode, outer ML-DSA-65 sig, receipt) | `21_000` | Charged upfront before contract execution. |

**Exact Gas Formula (Checked `u64` / `U256`):**
$$\text{Gas}(\text{tx}) = \text{txBaseGas} + \sum_{k} \left(\text{usage}[k] \times \text{gasWeights}[k]\right)$$

#### 4.1.2 `FuelMeter` Integration & Precedence (`ledger:gas_limit_exceeded` vs. `vm:fuel_exhausted`)

- For every ledger transaction, the effective execution budget passed to `FuelMeter` is:
  $$\text{budget} = \min\big(\text{tx.fee.gasLimit},\; \text{policy.maxTxGas},\; \text{genesis.limits.maxFuel}\big)$$
- Before contract code starts, the kernel charges `txBaseGas + accessListReads * w_r + accessListWrites * w_w`. If this upfront charge exceeds `budget`, execution never starts and fails with **`ledger:gas_limit_exceeded`**.
- During execution, `FuelMeter` debits every counter in real time using the exact weights from `chronolog-fee-policy/v1` (so `1 Fuel Unit === 1 Gas Unit`).
- If the meter trips:
  - When `tx.fee.gasLimit <= genesis.limits.maxFuel` → deterministic code **`ledger:gas_limit_exceeded`** (sender under-supplied gas).
  - When `tx.fee.gasLimit` reached the log's hard safety cap `genesis.limits.maxFuel` → deterministic code **`vm:fuel_exhausted`**.
  - In **both** cases, `gasUsed = budget`, state rolls back atomically, and the fee payer is charged `budget * effectiveGasPrice`.

---

### 4.2 `chronolog-fee-policy/v1` Canonical CAS Schema & `$fees` Control Topic

```ts
export interface ChronologFeePolicyV1 {
  readonly format: 'chronolog-fee-policy/v1'
  readonly v: 1
  /** AssetId (32B) used to denominate gas fees and storage deposits (e.g. native Mainnet token). */
  readonly feeAssetId: Uint8Array
  /** Target gas per settled height (EIP-1559 equilibrium point; typically maxBlockGas / 2). */
  readonly targetBlockGas: bigint          // u64 > 0
  /** Hard upper cap on total gas across all txs in one settled height. */
  readonly maxBlockGas: bigint             // u64 >= targetBlockGas
  /** Hard upper cap on a single transaction's gasLimit. */
  readonly maxTxGas: bigint                // u64 <= maxBlockGas
  /** Floor base fee per gas unit (U256, 32B LE). Prevents zero-fee DoS. */
  readonly minBaseFeePerGas: Uint8Array
  /** Ceiling base fee per gas unit (U256, 32B LE). */
  readonly maxBaseFeePerGas: Uint8Array
  /** EIP-1559 elasticity denominator D (default: 8 => max ±12.5% per height). */
  readonly baseFeeChangeDenominator: bigint // u64 >= 2
  /** Fee distribution basis points (MUST satisfy burnBps + treasuryBps + validatorBaseBps === 10_000). */
  readonly burnBps: number                 // 0..10_000
  readonly treasuryBps: number             // 0..10_000
  readonly validatorBaseBps: number        // 0..10_000
  /** Priority tip split between block proposer and $staking validator pool (proposerTipBps <= 10_000). */
  readonly proposerTipBps: number          // 0..10_000 (remainder goes to validatorFeePool)
  /** System vaults in `$assets` for fee routing & storage escrow. */
  readonly treasuryVaultId: Uint8Array     // bstr(32)
  readonly validatorFeePoolVaultId: Uint8Array // bstr(32)
  readonly storageEscrowVaultId: Uint8Array    // bstr(32)
  /** Refundable storage deposit per net new canonical CBOR state byte (U256, 32B LE). */
  readonly storageDepositPerByte: Uint8Array
  /** Refund percentage in bps when state bytes are freed (e.g. 9_000 = 90% refund, 10% burned/retained to deter churn). */
  readonly storageRefundBps: number        // 0..10_000
  /** Hard gas ceiling for UP-3 `precheckOp` mempool gate (default: 50_000). */
  readonly precheckMaxGas: bigint
  /** Complete integer gas weight table (§4.1.1). */
  readonly gasWeights: Readonly<Record<string, number>>
}
```

**`$fees` Control Topic State:**
```ts
export interface FeesTopicState {
  readonly policyRef: string               // CAS ref to active `chronolog-fee-policy/v1`
  readonly currentBaseFee: Uint8Array      // U256 (32B LE) active for next height h
  readonly lastSettledHeight: bigint       // u64
  readonly lastBlockGasUsed: bigint        // u64
  readonly totalFeesBurned: Uint8Array     // U256 (32B LE)
  /** Per-actor monotonic transaction sequence numbers (`accountNonces[authorId] -> next expected u64`). */
  readonly accountNonces: CasMapRef<Uint8Array, bigint>
  /** Per-topic storage accounting (`topicName -> { bytes: u64, depositHeld: U256 }`). */
  readonly storageLedger: CasMapRef<string, { readonly bytes: bigint; readonly depositHeld: Uint8Array }>
}
```

---

### 4.3 EIP-1559 Dynamic Base Fee Adjustment & Fee Routing (Pure Integer Math)

#### 4.3.1 Per-Transaction Fee Escrow & Settlement

Every transaction targeting a fee-enabled partition carries:
```ts
export interface TransactionFeeHeader {
  readonly feeVaultId: Uint8Array          // bstr(32) VaultId holding policy.feeAssetId
  readonly gasLimit: bigint                // u64
  readonly maxFeePerGas: Uint8Array        // U256 (32B LE)
  readonly maxPriorityFeePerGas: Uint8Array // U256 (32B LE)
  readonly maxStorageDeposit: Uint8Array   // U256 (32B LE) cap on storage deposit for this tx
}
```

At execution time in settled height $h$ with active base fee $B_h$:
1. **Validation:**
   - Check `tx.nonce === accountNonces[tx.authorId]` (default `0n`). Mismatch → **`ledger:invalid_nonce`** (no fee charged, no nonce increment, rejected).
   - Check `gasLimit > 0 && gasLimit <= policy.maxTxGas` and `blockGasUsedSoFar + gasLimit <= policy.maxBlockGas`.
   - Check `maxFeePerGas >= B_h` and `maxPriorityFeePerGas <= maxFeePerGas` (else **`ledger:insufficient_fee`**).
   - Compute `maxEscrow = maxFeePerGas * gasLimit` (checked `U256`). Withdraw `maxEscrow` from `feeVaultId` into kernel fee escrow (if insufficient balance or frozen → **`ledger:insufficient_fee`**).
   - Increment `accountNonces[tx.authorId] += 1n` (nonce advances even if the contract later reverts, preventing free replay).
2. **Effective Gas Price:**
   $$\text{priorityFee} = \min\big(\text{maxPriorityFeePerGas},\; \text{maxFeePerGas} - B_h\big)$$
   $$\text{effectiveGasPrice} = B_h + \text{priorityFee}$$
3. **Post-Execution Fee Settlement (runs unconditionally after contract exit, rollback, or trap):**
   - `totalFee = gasUsed * effectiveGasPrice`
   - `refund = maxEscrow - totalFee` → deposited back to `feeVaultId`.
   - `baseFeeTotal = gasUsed * B_h`
   - `tipTotal = gasUsed * priorityFee`
   - **Exact Zero-Dust Split of `baseFeeTotal`:**
     $$\text{burnAmount} = \left\lfloor \frac{\text{baseFeeTotal} \times \text{burnBps}}{10{,}000} \right\rfloor$$
     $$\text{treasuryAmount} = \left\lfloor \frac{\text{baseFeeTotal} \times \text{treasuryBps}}{10{,}000} \right\rfloor$$
     $$\text{validatorBaseAmount} = \text{baseFeeTotal} - \text{burnAmount} - \text{treasuryAmount}$$
   - **Exact Zero-Dust Split of `tipTotal`:**
     $$\text{proposerTip} = \left\lfloor \frac{\text{tipTotal} \times \text{proposerTipBps}}{10{,}000} \right\rfloor$$
     $$\text{validatorPoolTip} = \text{tipTotal} - \text{proposerTip}$$
   - Burn `burnAmount` from `feeAssetId` supply (`$assets.supplies`), credit `treasuryAmount` to `treasuryVaultId`, credit `proposerTip` to height $h$'s block proposer vault (supplied by Spec 03 settlement certificate), and credit `validatorBaseAmount + validatorPoolTip` to `validatorFeePoolVaultId`.
   - **Conservation Equality:** $\text{burnAmount} + \text{treasuryAmount} + \text{proposerTip} + \text{validatorBaseAmount} + \text{validatorPoolTip} \equiv \text{totalFee}$ (exact integer identity, zero dust lost or created).

#### 4.3.2 End-of-Height Base Fee Update ($B_h \to B_{h+1}$)

At the conclusion of settled height $h$ with total consumed gas $G_{\text{used}} = \sum_{tx \in h} \text{gasUsed}(tx)$, target gas $G_{\text{target}} = \text{policy.targetBlockGas}$, and denominator $D = \text{policy.baseFeeChangeDenominator}$:

```ts
function computeNextBaseFee(
  currentBaseFee: bigint,
  blockGasUsed: bigint,
  policy: ChronologFeePolicyV1,
): bigint {
  const target = policy.targetBlockGas
  const denom = policy.baseFeeChangeDenominator
  const minFee = u256FromBytes(policy.minBaseFeePerGas)
  const maxFee = u256FromBytes(policy.maxBaseFeePerGas)

  if (blockGasUsed === target) {
    return currentBaseFee
  }
  if (blockGasUsed > target) {
    const gasDelta = blockGasUsed - target
    // Pure integer floor division; max(1n, ...) ensures strict upward movement under congestion
    const rawDelta = (currentBaseFee * gasDelta) / target / denom
    const feeDelta = rawDelta > 1n ? rawDelta : 1n
    const next = currentBaseFee + feeDelta
    return next > maxFee ? maxFee : next
  } else {
    const gasDelta = target - blockGasUsed
    const feeDelta = (currentBaseFee * gasDelta) / target / denom
    const next = currentBaseFee > feeDelta ? currentBaseFee - feeDelta : 0n
    return next < minFee ? minFee : next
  }
}
```

All arithmetic executes in arbitrary-precision exact integers (`U256` / `BigInt`) with zero floating-point operations, guaranteeing bit-identical $B_{h+1}$ across every node and runtime.

---

### 4.4 Fast Pre-Execution Mempool Gate (`precheckOp`, Upstream Hook `UP-3`)

Open or permissionless logs cannot wait until after BFT consensus to reject unfunded spam or invalid nonces. Upstream Hook **UP-3** adds a fast, read-only, deterministic mempool gate in `@chronolog/materializer` / `@chronolog/authority`:

```ts
export interface PrecheckContext {
  readonly logId: string
  readonly partition: CasPartition
  /** Read-only snapshot of latest settled `$fees`, `$assets`, `$admission`, `$reducers` state. */
  readonly settledTopics: Readonly<Record<string, JsonValue>>
  readonly cas: ContentAddressedStore
  /** Optional pending nonce offset in local mempool for the same author (0 for strict next-block check). */
  readonly pendingNonceOffset?: bigint
  /** Maximum pending txs allowed per author in local mempool (default: 16). */
  readonly maxPendingPerAuthor?: number
}

export type PrecheckResult =
  | {
      readonly ok: true
      readonly authorId: Uint8Array
      readonly nonce: bigint
      readonly effectivePriorityFee: bigint
      readonly estimatedGas: bigint
      readonly gasUsedInPrecheck: bigint
    }
  | {
      readonly ok: false
      readonly code:
        | 'ledger:invalid_nonce'
        | 'ledger:insufficient_fee'
        | 'ledger:gas_limit_exceeded'
        | 'ledger:access_list_violation'
        | 'vm:invalid_output'
        | 'vm:module_rejected'
        | 'wasm2:float_forbidden'
        | string
      readonly detail?: string
    }

export function precheckOp(op: SignedOperation, ctx: PrecheckContext): PrecheckResult
```

**Strict Cheapest-First Evaluation Order (Anti-DoS):**
1. **Envelope & Size Bounds (~10 µs):** Reject malformed CBOR, oversized payloads (`> maxOpBytes`), unsorted/oversized `accessList`, or `gasLimit > policy.maxTxGas` before touching crypto.
2. **Fee Policy Bounds (~5 µs):** Verify `maxFeePerGas >= currentBaseFee`, `maxPriorityFeePerGas <= maxFeePerGas`, and `gasLimit >= upfrontGas(tx)` (else `ledger:insufficient_fee` or `ledger:gas_limit_exceeded`).
3. **Nonce Check (~20 µs):** Look up `expected = $fees.accountNonces[authorId]`. Require `tx.nonce === expected + (ctx.pendingNonceOffset ?? 0n)` (and `pendingNonceOffset < maxPendingPerAuthor`). Mismatch → **`ledger:invalid_nonce`**.
4. **Vault Solvency Check (~30 µs):** Look up `feeVault = $assets.vaults[tx.fee.feeVaultId]`. Verify existence, `feeVault.assetId === policy.feeAssetId`, `!feeVault.frozen`, ownership by `authorId`, and `feeVault.balance >= maxFeePerGas * gasLimit + maxStorageDeposit` (else **`ledger:insufficient_fee`**).
5. **ML-DSA-65 Signature Verification (~150 µs, digest-cached):** Verify outer operation signature via `verifyMLDSA65Sync` (`chronolog/ML-DSA-65/v1`).
6. **Optional Contract `precheck()` Hook (Capped at `policy.precheckMaxGas`):** If the target `chronolog-wasm/v2` module exports `precheck`, invoke it in strict `readOnly = true` mode with `FuelMeter(policy.precheckMaxGas)` and the transaction's declared `readKeys`. Used for custom smart-wallet authorization, sponsor fee vaults, or session-key validation.

**Safety Rule:** `precheckOp` is an admission filter for relays, mempools, and block proposers (Spec 03). Every settled block still re-executes nonce, fee, and authorization checks deterministically against the exact settled state prefix, so stale mempool snapshots can never cause consensus divergence.

---

### 4.5 State Storage Deposits & Refundable Rent

Unbounded state growth increases storage and Merkle-witness costs for every replica forever. Chronolog already tracks exact canonical CBOR topic sizes (`maxTopicStateBytes`, `packages/materializer/src/json-tree.ts`). Ledger partitions layer deterministic **refundable storage deposits** directly on top:

1. **Byte Accounting:** At transaction commit (after all topic writes and `cas_put` calls succeed, before final fee settlement):
   - For each modified topic $t$, compute `newBytes(t)` (exact canonical CBOR byte size of modified `chronolog-cas-map/v1` entries + newly pinned CAS blobs owned by $t$).
   - Enforce `newBytes(t) <= genesis.limits.maxTopicStateBytes` (exceeding fails deterministically with **`vm:limit`**).
   - Compute signed `deltaBytes(t) = newBytes(t) - storageLedger[t].bytes`.

2. **Growth Deposit (`deltaBytes > 0`):**
   - `requiredDeposit = BigInt(deltaBytes) * storageDepositPerByte` (checked `U256`).
   - Require `totalRequiredDeposit <= tx.fee.maxStorageDeposit` (else **`ledger:insufficient_fee`**).
   - Withdraw `requiredDeposit` from `tx.fee.feeVaultId` and deposit into `policy.storageEscrowVaultId`.
   - Update `storageLedger[t].bytes = newBytes(t)` and `storageLedger[t].depositHeld += requiredDeposit`.

3. **Pruning Refund (`deltaBytes < 0`):**
   - Let `freedBytes = BigInt(-deltaBytes)`.
   - Compute `rawRefund = (freedBytes * storageDepositPerByte * BigInt(policy.storageRefundBps)) / 10_000n`.
   - Cap `actualRefund = min(rawRefund, storageLedger[t].depositHeld)` (prevents inflation if governance ever raises `storageDepositPerByte`!).
   - Transfer `actualRefund` from `policy.storageEscrowVaultId` to `tx.fee.feeVaultId`.
   - Compute retained churn fee `churnFee = min(freedBytes * storageDepositPerByte, storageLedger[t].depositHeld) - actualRefund` and burn it (or route to `treasuryVaultId`), decrementing `storageLedger[t].depositHeld -= (actualRefund + churnFee)`.

4. **Global Escrow Invariant:** At every settled height:
   $$\text{vaults}[\text{storageEscrowVaultId}].\text{balance} \;\equiv\; \sum_{t} \text{storageLedger}[t].\text{depositHeld}$$

---

## 5. Threat Model, Formal Verification Obligations & Acceptance Tests

### 5.1 Adversarial Threat Model

| Attack Vector | Mechanism | Mitigation in Spec 02 | Deterministic Code |
| :--- | :--- | :--- | :--- |
| **Float / NaN Consensus Split** | Malicious contract exploits platform-specific NaN payloads, subnormals, or x86/ARM rounding differences. | Load-time ban on all `f32`/`f64` types, constants, and opcodes (`forbidFloats: true`); float-free instrumentation; `chronolog:math256` integer intrinsics. | `wasm2:float_forbidden` |
| **Asset Inflation / Double-Spend** | Contract duplicates a `Bucket` handle, overflows a `U256` balance, or mints without authority. | Kernel-owned monotonic `handleId` with write-once `consumed` latch; checked `U256` math; capability rules in immutable `chronolog-asset-def/v1`. | `ledger:invalid_bucket_handle`, `ledger:supply_overflow`, `ledger:capability_denied` |
| **Dangling / Leaked Asset Value** | Buggy or malicious contract withdraws from a vault and forgets to deposit/burn the bucket. | Mandatory frame-exit and top-level `liveBuckets.size === 0` barrier triggering full atomic rollback. | `ledger:unconsumed_bucket` |
| **Direct / Cross-Contract / Read-Only Reentrancy** | Callee `B` re-enters `A` (mutably or via `subquery`) while `A`'s invariants are mid-update. | ABI-level `CallStackGuard` tracking `activeMutableTopics`; blocks mutable reentrancy unconditionally and read-only reentrancy unless explicitly opted-in per query method in manifest. | `ledger:reentrancy_blocked` |
| **Undeclared State Access / Parallelism Break** | Contract dynamically computes a key outside `accessList` to cause data races or incomplete light-client witnesses. | `WasmAccessListEnforcer` checks every read/write/vault op before touching state; undeclared access traps immediately. | `ledger:access_list_violation` |
| **Gas / CPU / Stack DoS** | Infinite loops, deep recursion, huge bulk `memory.copy`, or massive memory growth. | Basic-block fuel instrumentation + dynamic bulk-memory charging + weighted call-depth global + declared memory ceiling. | `ledger:gas_limit_exceeded`, `vm:fuel_exhausted`, `vm:stack_exhausted`, `vm:limit` |
| **Host OOM Masquerading as Rejection** | Memory-constrained replica fails `memory.grow` below declared max and diverges from healthy replicas. | `__chronolog_grow_refused` flag distinguishes host OOM (`HostFaultError`, halts op) from declared-max refusal (deterministic `-1`). | `HostFaultError` (never recorded) |
| **Unfunded Mempool Spam / Nonce Replay** | Attacker floods open-log mempool with zero-balance or replayed ops. | Cheapest-first `precheckOp` (UP-3) validates size, fee floor, nonce, vault solvency, and ML-DSA-65 sig before consensus gossip; settled execution increments nonce even on revert. | `ledger:invalid_nonce`, `ledger:insufficient_fee` |
| **Rounding Dust Drain** | Repeated tiny transactions exploit floor/ceil rounding in fee splits or storage refunds. | Exact remainder accounting (`validatorBase = total - burn - treasury`); storage refunds capped at `depositHeld`; upward base fee `max(1, delta)`. | Invariant-preserved |

---

### 5.2 Formal Verification Obligations (Lean 4 & TLA+)

Implementations of Spec 02 MUST discharge the following machine-checked verification artifacts (stored under `formal/lean/LedgerVM/` and `formal/tla/LedgerVM.tla`):

1. **Lean 4 Theorem `asset_conservation`:**
   For every reachable state $\Sigma$ produced by any sequence of Asset Kernel operations where $\Lambda.\text{liveBuckets} = \emptyset$:
   $$\forall a \in \text{dom}(\Sigma.\text{defs}),\quad \sum_{\substack{v \in \Sigma.\text{vaults} \\ v.\text{assetId} = a}} v.\text{balance} \;=\; \Sigma.\text{supplies}[a].\text{totalSupply}$$
   and across any single committed transaction $\Sigma \to \Sigma'$:
   $$\Sigma'.\text{supplies}[a].\text{totalSupply} - \Sigma.\text{supplies}[a].\text{totalSupply} \;=\; \text{minted}(a) - \text{burned}(a).$$

2. **Lean 4 Theorem `bucket_linearity`:**
   Every allocated `Bucket` handle $h$ transitions monotonically along $\text{unallocated} \to \text{live}(f) \to \text{consumed}$, belongs to at most one frame $f$ at any step, and cannot be consumed twice.

3. **Lean 4 Theorem `fee_zero_dust_and_bounds`:**
   - For all $B_h \in [\text{minBaseFee}, \text{maxBaseFee}]$, $G_{\text{used}} \in [0, G_{\text{max}}]$, `computeNextBaseFee` produces $B_{h+1} \in [\text{minBaseFee}, \text{maxBaseFee}]$ without overflow.
   - For all `baseFeeTotal` and valid `burnBps + treasuryBps + validatorBaseBps == 10_000`, `burnAmount + treasuryAmount + validatorBaseAmount == baseFeeTotal`.
   - For all storage deposit/refund sequences, `vaults[storageEscrowVaultId].balance == Σ storageLedger[t].depositHeld`.

4. **Lean 4 Theorem `parallel_wave_determinism`:**
   Given a conflict-free wave of transactions whose executions respect `WasmAccessListEnforcer`, executing them concurrently against snapshot $\Sigma_0$ and merging deltas in canonical index order yields a state $\Sigma_{\text{par}}$ strictly equal to sequential execution $\Sigma_{\text{seq}}$.

5. **TLA+ Model (`LedgerVM.tla`):**
   Models arbitrary nested `subcall` / `subquery` call trees (up to depth 16), bucket transfers, mid-call reverts, fee escrows, and `CallStackGuard`, model-checked with TLC for invariants:
   - `InvNoDanglingBuckets`: committed transaction implies `liveBuckets = {}`.
   - `InvNoMutableReentrancy`: no topic appears twice in `activeMutableTopics`.
   - `InvAtomicRollback`: any aborted transaction leaves all topic state and vault balances identical to pre-tx state (modulo fee settlement and nonce increment).
   - `InvStorageEscrowConservation`: escrow balance equals sum of per-topic `depositHeld`.

---

### 5.3 Acceptance Test Suite & Cross-Runtime Conformance Gates

All acceptance tests MUST pass before merging `UP-1`, `UP-3`, or the `chronolog-ledger` VM package:

| Gate ID | Category | Concrete Test Vectors & Pass Criteria |
| :--- | :--- | :--- |
| **VM-01** | Float Rejection Matrix | Synthesize minimal `.wasm` modules for EVERY forbidden float construct: `f32`/`f64` param, return, local, global, `f32.const`, `f64.const`, `f32.load`, `f64.store`, `f32.add`, `f64.eq`, `i32.trunc_f32_s`, `i32.reinterpret_f32`, `0xfc 0x00` (`trunc_sat`). **Assert:** 100% rejected at load time with `wasm2:float_forbidden`; instrumented valid integer module also passes `ledger-strict` validator with zero float locals. |
| **VM-02** | Feature & Bounds Rejection | Modules with relaxed SIMD (`0xfd >= 0x100`), `v128` on host boundaries (`v128_boundary`), float-lane SIMD under `forbidFloats`, atomics (`0xfe`), shared memory, memory64, multi-memory, `ref.null`, `table.get`, exceptions (`try_table`), start section, missing memory `max`, undeclared host import, mismatched import signature, or exported `__chronolog_fuel`. **Assert:** 100% rejected with `vm:module_rejected` (or `wasm2:float_forbidden` for float-lane SIMD). |
| **VM-03** | Asset Kernel Conservation & Fuzzing | Property-based test (10,000 randomized multi-contract tx sequences with `define_asset`, `mint`, `withdraw`, `split`, `merge`, `deposit`, `burn`, `recall`, NFTs, and nested subcalls). **Assert:** `Σ vault.balance === totalSupply` after every single tx; intentional dangling bucket in top-level OR nested subcall always returns `ledger:unconsumed_bucket` and rolls back 100% of topic/vault/effect mutations. |
| **VM-04** | Reentrancy Guard Matrix | (a) Direct `A -> A` mutable subcall → `ledger:reentrancy_blocked`; (b) Indirect `A -> B -> A` mutable subcall → `ledger:reentrancy_blocked`; (c) Read-only `A -> B -> A.query` without manifest opt-in → `ledger:reentrancy_blocked`; (d) Read-only `A -> B -> A.query` WITH explicit `allowReadOnlyReentrancyQueries: ['query']` → succeeds read-only and rejects any attempted state write. |
| **VM-05** | Access List & Parallel Equivalence | (a) Contract reading or writing one undeclared key/vault → `ledger:access_list_violation` + rollback; (b) 500-tx mixed batch executed sequentially vs. parallel conflict-graph wave scheduler → **identical `partitionRoot`, `stateRoot`, `executionState`, `UsageVector`, and receipts**; (c) Minimal `chronolog-state-proof/v1` witness replays the batch identically on a stateless verifier. |
| **VM-06** | Gas, EIP-1559 & Storage Economics | (a) 100 consecutive full blocks (`G_used = 2 * G_target`) and 100 empty blocks (`G_used = 0`) match reference exact-integer EIP-1559 trajectory; (b) Reverted/OOG tx (`ledger:gas_limit_exceeded`) charges exact `gasLimit * effectiveGasPrice`, increments nonce, rolls back mutations, and satisfies `burn + treasury + proposer + validatorPool === totalFee`; (c) State growth/pruning satisfies `escrow.balance === Σ depositHeld` even across `storageDepositPerByte` parameter changes. |
| **VM-07** | `precheckOp` Mempool Gate (UP-3) | Adversarial spam suite (bad ML-DSA-65 sig, wrong nonce, frozen vault, insufficient balance for `maxFeePerGas * gasLimit + maxStorageDeposit`, `maxFeePerGas < currentBaseFee`, runaway `precheck()` exceeding `precheckMaxGas`). **Assert:** 100% rejected with zero state/CAS mutation and exact canonical error code (`ledger:invalid_nonce`, `ledger:insufficient_fee`, `ledger:gas_limit_exceeded`). |
| **VM-08** | 3-Runtime Cross-Engine Byte Determinism | Run the full VM-01 through VM-07 corpus across **Node.js (V8)**, **Headless Chromium**, and **Cloudflare `workerd`**, verifying zero host-native imports (`tools/package-peer-session.mjs` Tier-1 check) and **bit-identical** `stateRoot`, `partitionRoot`, `UsageVector`, `Gas`, and CBOR receipts across all three engines. |
