# 04 — Executable Transition Semantics (`CRL`)

**Status:** Active working draft; the context, bounds and escrow example rewritten 2026-12-22 for a kernel that knows no module. No wire format is frozen ([Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)).  
**Central Question:** *What is the smallest structurally total, formally verifiable machine capable of expressing economic transition predicates portably across Lean 4, TypeScript, and a single statically bundled WASM interpreter?*  
**Sole Canonical Owner Of (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** `CRL` AST (`Ty` including `OutcomeTy`, complete `Expr`), typing rules, aggregate type-expansion and scratch bounds, structurally total Lean 4 `evalExpr` / `evalProgram`, exact cumulative cost semantics (`stepCostExpr`, `staticMaxSteps`, `staticMaxScratchBytes`), `crl-interpreter.wasm` ABI and float-free instrumentation profile, extended `nanoda-lean4.wasm` proposition/AST verifier, `chronolog-proof-cert/v2`, and the views predicates see (`TransitionContext`).  
**Imports Normatively From:**
* [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md) — Normative Hash Preimage Registry (§2.2), Strict Ledger CBOR Profile (§2.3), `CR-6` / `CR-8`.
* [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) — `U256`, `OwnershipGuard`, `VersionedObject`, `ProposedIdentity`, `ProposedObject`, `TransitionIntent`, `SignedStatement`, `Capability`, the consumption effect (§1.3), the conservation checker, and the six-stage transition kernel (§2.2).
* [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md) — Authoritative Phase 0–7 roadmap (§4) and the 11 golden conformance vectors (§5).  
**Upstream References:** [`docs/VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md), [`specs/lean/LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean), [`specs/lean/wasi-checker/src/main.rs`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs), [`packages/records/src/verification-objects.ts`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts), [`packages/verify/src/lean.ts`](file:///home/werg/chronolog/packages/verify/src/lean.ts), [`packages/kernel/src/fuel.ts`](file:///home/werg/chronolog/packages/kernel/src/fuel.ts), [`packages/materializer/src/wasm-instrumentation.ts`](file:///home/werg/chronolog/packages/materializer/src/wasm-instrumentation.ts), [`packages/peer-session/src/workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts)

> **Working-Draft & Roadmap Alignment Policy (`§5`):** Per [Spec 00 §2](00-CHRONOLOG-REFACTORS.md) and [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md), **Phase 0** requires the executable Lean 4 reference evaluator (`formal/lean/ChronologLedger/`), the independent TypeScript reference evaluator (`@chronolog-ledger/crl-ref`), Strict Ledger CBOR codecs, and bit-identical agreement on all **11 golden conformance vectors**. No wire tag or opcode numbering freezes before those vectors pass. The float-free `crl-interpreter.wasm` (`crates/crl-interpreter`, pinned by `CRL_INTERPRETER_SHA256`) already exists and is tested against both (§6.4). Upstream strict `forbidFloats` instrumentation, static `workerd` build-manifest pinning, and the extended `nanoda-lean4.wasm` proposition/AST checker are **Phase 3 (`CR-6`)** designs with no code.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

---

## 1. Design Philosophy — One Directly Interpreted Small Formal Core (`CRL`)

Earlier exploratory drafts proposed a dual-toolchain stack (Lean-to-WASM and Lean-to-RISC-V compilers, a `no_std` Rust contract SDK with a custom linearity checker, a Rust-to-Lean extraction pipeline, and dynamic WASM contract loading). That design compounds compiler-correspondence obligations, breaks Cloudflare Workers portability, and enlarges the trusted computing base (TCB) by orders of magnitude.

`chronolog-ledger` instead adopts **one tiny, directly executable, structurally total contract language — `CRL` (Chronolog Resource Language)** — specified as a complete inductive AST and structurally total evaluator in **Lean 4**, stored as canonical data in Chronolog CAS (`chronolog-crl-ast/v2`), and evaluated by three implementations that must agree: the Lean 4 model, the TypeScript reference evaluator, and **one fixed, float-free WASM interpreter (`crl-interpreter.wasm`)**. A ledger binding's signed config chooses which of the last two runs predicates on replicas (`predicates: 'reference' | 'wasm'`, §5.1).

```text
                       Lean 4 (`ChronologLedger.CrlEval`)
              ┌────────────────────────┴────────────────────────┐
              │                                                 │
   Machine-checked contract proofs                   Canonical `CRL` AST data
   (Phase 3 design: extended `nanoda-lean4.wasm`     (`chronolog-crl-ast/v2`; `programRef`
    via `chronolog-proof-cert/v2`)                    is its CAS leaf hash)
              │                                                 │
              └────────────────────────┬────────────────────────┘
                                       ▼
          Predicate engine named by the binding config: the TS reference
          evaluator (`reference`) or `crl-interpreter.wasm` (`wasm`, float-free
          `no_std` Rust, pinned by SHA-256, called through `chronolog:wasm`)
                                       │
                                       ▼
          Six-stage transition kernel & Universal Conservation
                       Checker (Spec 03 §2.2–§2.3)
                                       │
                                       ▼
              Ledger topic state on the page log (Spec 03 §1.3)
```

### 1.1 Three Hard Problems Solved at Once

1. **Tiny TCB & Zero Per-Contract Compiler Gap:**  
   Because a `CRL` contract is *canonical AST data* rather than compiled machine code, Lean 4 theorems reason directly over `CRL.evalProgram program ctx` — the exact AST executed at runtime. There is no per-contract JS-to-Lean, Rust-to-Lean, or Lean-to-WASM compiler in the TCB; interpreter correspondence need only be established once for `crl-interpreter.wasm ⇔ CRL.evalProgram`.
2. **One Pinned Interpreter, No Per-Contract WASM (`CR-6`):**  
   A new `CRL` contract is data, so deploying it never compiles WASM. The only WASM module is `crl-interpreter.wasm`, which a ledger replica holds in its CAS (`LedgerContent.interpreter`, `packages/runtime/src/ledger-session.ts`) and the binding config names (`crl: 'cas:sha256-…'`). Standard Cloudflare Workers prohibit dynamic `WebAssembly.Module` compilation from bytes fetched from CAS ([`workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts#L42-L68)); statically bundling the one interpreter behind a build manifest (§3.3) is the Phase 3 design for `workerd`.
3. **Clean Future Path to Transparent Post-Quantum Proving (Phase 5):**  
   Proving one small, float-free, directly interpreted `CRL` transition evaluator as an entry of Chronolog's registry of proof verifiers avoids cross-ISA compiler equivalence between WASM and RISC-V while keeping a single canonical transition relation across execution, stateless verification, and future validity proofs.

### 1.2 Explicit Separation of Correctness Claims & TCB

Each assurance claim in `CRL` has an explicit mechanism, phase, and honest boundary:

| Property | Established By | Phase | Scope / Honest Boundary |
| :--- | :--- | :--- | :--- |
| **Termination** | Lean 4 `evalExpr` runs a plan compiled from the checked program by recursion on its depth, with folds over finite `Vec`s (no evaluation fuel parameter) | Phase 0 | Unconditional for all well-typed `CRL` programs. |
| **Abstract Step & Scratch Bounds** | Exact cumulative cost semantics `stepCostExpr` + static upper bounds `staticMaxSteps` / `staticMaxScratchBytes` | Phase 0 | `stepCostExpr ≤ staticMaxSteps` is proved in Lean 4 (`step_cost_sound`); independent of WASM instruction counts. |
| **Operational Resource Metering** | Chronolog's per-fact fuel: the fold meters each ledger fact against its domain's `factFuel` (5,000,000) and charges one fuel per 10,000 WASM instructions (§5.1) | Now | Bounds the reducer and any `chronolog:wasm` call. |
| **Determinism** | Pure first-order semantics, zero floats, Strict Ledger CBOR (Spec 00 §2.3), frozen materialized inputs | Phase 0 / 3 | Bit-identical outcome and statement fuel across Lean 4, the TS reference and `crl-interpreter.wasm`, tested on Node (§6.4); Chromium and `workerd` are not tested. |
| **Linearity, Conservation & Output Allocation** | The Stage 4 conservation checker, and allocation of each output to at most one input (Spec 03 §2.3–§2.4) | Phase 0–1 | Enforced outside `CRL`: a predicate that accepts everything cannot mint or destroy, and no output can settle two inputs. |
| **Authorization & Functional Correctness** | Contract-specific Lean 4 theorems; checking them on-log against **policy-supplied propositions** by extended `nanoda-lean4.wasm` is the Phase 3 design (§4) | Phase 1 / 3 | The escrow theorems are stated over the Lean ledger `transition` (§6.3); no on-log proof check exists. |
| **Interpreter Correspondence (`FM-7`)** | 3-way differential testing (Lean 4 vs TS ref vs `crl-interpreter.wasm`, §6.4), formal audit, and future Low\*/Aeneas verification | Phase 3 | Not machine-proved; minimized by keeping `crl-interpreter` small (about 1,400 lines of float-free `no_std` Rust). |
| **Protocol & Finality Correctness** | Chronolog's fold and anchor finality (`decideDomain`), TLA+ models | Phase 2–4 | Separate from single-transition predicate validity. |

---

## 2. Exact Grammar, Type System, Aggregate Caps & Context ABI (`P0.8`, `P0.15`)

A `CRL` program is a **stateless, pure validation predicate** invoked by Stage 5b of Spec 03's six-stage kernel ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)). Every invocation inspects the immutable post-hash materialized `TransitionContext` and returns a terminal `Outcome` (`accept` or `reject(code)`).

### 2.1 Type System (`Ty`) & Alignment with Spec 03 (`P0.8`, `P0.2`)

Every `CRL` expression has a statically checked type from the closed inductive `Ty`, which explicitly includes `OutcomeTy` (`Ty.outcome`) for terminal predicate bodies and aligns all fungible quantities with **Spec 03's canonical `U256`**:

| Type (`Ty`) | Value Type? | Canonical Strict Ledger CBOR Encoding (Spec 00 §2.3) | Usage & Bounds |
| :--- | :---: | :--- | :--- |
| `Bool` | Yes | CBOR simple `false`/`true` (1 B) | Logical truth value. |
| `U64` | Yes | CBOR unsigned int `0 .. 2^64 - 1` (≤ 9 B; exact `bigint` in TS, `UInt64` in Lean) | `effectiveTimeMs`, `authorityCutMs`, object `version`, indices, `VecLen`. |
| `U256` | Yes | **Exact `bstr(32)` unsigned big-endian** (34 B; no leading-zero stripping) | **The only quantity type across Specs 03–06**, supply caps, `MulDivFloor`. |
| `Bytes32` | Yes | Exact `bstr(32)` (34 B) | `principalId`, `ObjectId`, `ResourceId`, `logId`, `domainIdHash`, `txId`, statement digest, unit id, `CasRef` digest. |
| `Bytes(maxLen)` | Yes | `bstr` of length `0 .. maxLen` (`1 ≤ maxLen ≤ 4096`) | Bounded datums, capability tags, canonical encoded bytes. |
| `Option(T)` | Yes (if `T` is) | `null` (`None`) or `[1, v]` (`Some(v)`) | Checked arithmetic, safe indexing, optional `arbiter`, `DecodeDatum`. |
| `Record(fields)` | Yes (if all `T_i` are) | Deterministic CBOR map with strictly UTF-8-sorted unique keys (`1 .. 32` fields) | Structural product; field names canonically sorted. |
| `Variant(cases)` | Yes (if all `T_i` are) | 2-element CBOR array `[tagName, payload]` (`1 .. 32` cases, UTF-8-sorted unique tags) | Closed tagged sum; `MatchVariant` statically exhaustive. |
| `Vec(T, maxLen)` | Yes (if `T` is) | Definite-length CBOR array of `0 .. maxLen` elements (`1 ≤ maxLen ≤ 256`) | Statically bounded sequence for total `Fold`. |
| `OutcomeTy` | **No** | Terminal return type only (not serializable inside values or `Val`) | Result type of `Accept`, `Reject(code)`, and `Program.body`. |

**Explicitly excluded types:** `U128` (all quantities are `U256`), `f16`/`f32`/`f64` floats, signed arbitrary-precision `BigInt`, unbounded `String`/`Bytes`/`Vec`, pointers/references, closures/higher-order functions, recursive types, mutable references, and hash maps.

**Nothing is erased.** The views show every field of an object or output that carries value or authority. What a predicate sees of a capability is that one is there (`hasCapability`) and, for each `ActCap` used, the act (§2.4).

**Canonical `CasRef` Conversion (`P0.2`):** Spec 00 §2.3 encodes `CasRef` as `['cas', bstr(32)]` (rendered `cas:sha256-<64-hex>` at JS/JSON boundaries). When projecting a `CasRef` into `CRL`'s `Bytes32` (such as `OwnershipView.predicateRef`), the host passes its exact 32-byte CAS node digest (the framed CAS leaf hash `programRef` computes, `packages/crl-ref/src/ast.ts`; never a raw unframed blob hash).

### 2.2 Aggregate Type-Expansion, Context & Scratch Limits (`P0.15`)

Finite type bounds alone do not prevent exponential blowup (for example, `Vec(Vec(Bytes(1024), 256), 256)` is finite yet exceeds 67 MiB). `checkType` and `checkProgram` therefore compute exact recursive bounds `typeDepth : Ty → Nat` and `maxSerializedSize : Ty → Nat` and enforce hard protocol ceilings:

```text
typeDepth(Bool | U64 | U256 | Bytes32 | Bytes(_) | OutcomeTy) = 0
typeDepth(Option(T))      = 1 + typeDepth(T)
typeDepth(Vec(T, _))      = 1 + typeDepth(T)
typeDepth(Record(fs))     = 1 + max_{(_, T) ∈ fs} typeDepth(T)
typeDepth(Variant(cs))    = 1 + max_{(_, T) ∈ cs} typeDepth(T)

maxSerializedSize(Bool)           = 1
maxSerializedSize(U64)            = 9
maxSerializedSize(U256)           = 34
maxSerializedSize(Bytes32)        = 34
maxSerializedSize(Bytes(n))       = 5 + n
maxSerializedSize(Option(T))      = 3 + maxSerializedSize(T)
maxSerializedSize(Record(fs))     = 5 + Σ_{(k, T) ∈ fs} (5 + utf8Bytes(k) + maxSerializedSize(T))
maxSerializedSize(Variant(cs))    = 5 + max_{(tag, T) ∈ cs} (5 + utf8Bytes(tag) + maxSerializedSize(T))
maxSerializedSize(Vec(T, maxLen)) = 5 + maxLen * maxSerializedSize(T)
```

| Protocol Static Cap | Phase 0 Default | Where Enforced | Purpose |
| :--- | ---: | :--- | :--- |
| `MAX_TYPE_DEPTH` | `8` | `checkType` (deploy time) | Prevents deep nested `Option`/`Record`/`Variant`/`Vec` trees. |
| `MAX_SERIALIZED_TYPE_BYTES` | `16,384` (16 KiB) | `checkType` on all user/AST-constructed types (`datumTy`, `redeemerTy`, `MkRecord`, `MkVariant`, `EmptyVec`, `NoneOf`, `DecodeDatum`) | Prevents exponential finite-type blowup. |
| `MAX_ENCODE_CANONICAL_BYTES` | `4,096` (4 KiB) | `checkExpr` on `EncodeCanonical(e : T)` | Statically guarantees `EncodeCanonical(e)` fits in `Bytes(4096)` — never overflows `Bytes(maxLen)`! |
| `MAX_DATUM_BYTES` | `4,096` (4 KiB) | Spec 03 Stage 1d/1g & `DecodeDatum` | Bounds per-object Strict Ledger CBOR datum without silent truncation. |
| `MAX_ENCODED_CONTEXT_BYTES` | `65,536` (64 KiB) | `encodeTransitionContext` in both engines; Spec 03 Stage 5b (`bounds:exceeded`) | Hard cap on the serialized `TransitionContext`. |
| `MAX_SCRATCH_BYTES` | `1,048,576` (1 MiB) | `checkProgram` (`staticMaxScratchBytes`) | Keeps evaluation scratch inside the interpreter's fixed 2.75 MiB arena (module memory capped at 4 MiB). |
| `MAX_ENCODED_PROGRAM_BYTES` | `32,768` (32 KiB) | `checkProgram` (TS), `check_program` (WASM), the Lean parity oracle's wire reader | Untaken branches cost no scratch but still occupy the arena as request bytes and decoded tree. Without this bound, a checked 2.7 MB program with 320 untaken literal branches was accepted by Lean and TypeScript and exhausted the WASM arena. |
| Arena exhaustion | refusal `resource:arena_exhausted`, charged the whole fuel limit | `CrlWasmInterpreter` (`arena_status` export); `crlViaInvokeJson` (an `unreachable` trap from `chronolog:wasm`) | The allocator is a pure function of the request bytes, so exhaustion is deterministic under the pinned module and is never a `HostFaultError`. In the kernel it is a `predicate:fuel_exhausted` refusal. Measured worst case for checked programs on a 64 KiB context: 13.1 % of the 2.75 MiB arena (`conformance/crl-arena.test.ts`); this is measured, not proved. |
| `MAX_AST_NODES` | `4,096` | `checkProgram` | Bounds AST size and `nanoda-lean4.wasm` export size. |
| `MAX_AST_DEPTH` | `64` | `checkProgram` | Guarantees bounded stack depth in `crl-interpreter.wasm`. |
| `MAX_FOLD_NESTING` | `3` | `checkProgram` | Prevents super-polynomial abstract step blowup. |
| `MAX_TX_INPUTS` / `MAX_TX_REFS` / `MAX_TX_OUTPUTS` | `32` / `32` / `32` | Spec 03 Stage 1d & `TransitionContext` | Bounds transaction vectors. |
| `MAX_TX_DELTAS` / `MAX_TX_SIGNERS` / `MAX_TX_IMPORTS` | `16` / `16` / `8` | Spec 03 Stage 1d & `TransitionContext` | Bounds resource deltas, ML-DSA-65 signers, and imports. |
| `MAX_TX_STATEMENTS` / `MAX_TX_ACTS` | `16` / `16` | Spec 03 Stages 1d and 3h | Bounds signed statements and uses of `ActCap`s. |
| `MAX_TX_WITHDRAWALS` | `32` | Spec 03 Stage 1d | Bounds withdrawals from accounts. |
| `MAX_TX_ACCOUNTS` | `64` | Spec 03 Stage 3b & `TransitionContext` | Bounds the accounts a transition withdraws from or pays into. |
| `MAX_ENTRY_UNITS` | `16` | Spec 03 Stage 4a | Units in one resource entry. More would push `ObjectView` past `MAX_SERIALIZED_TYPE_BYTES`; an object holds more units in several objects. |
| `MAX_CAPS_SNAPSHOT` | `256` | `encodeTransitionContext`; `staticMaxSteps` of `CtxHasCap` | Bounds `ctx.caps`. |

*(Built-in top-level context collections such as `CtxInputs : Vec(ObjectView, 32)` are bounded element-wise by `maxSerializedSize(ObjectView) = 15,179 B ≤ 16,384 B` and collectively by `MAX_ENCODED_CONTEXT_BYTES = 65,536 B`; calling `EncodeCanonical(CtxInputs)` is statically rejected because `maxSerializedSize(Vec(ObjectView, 32)) > 4,096 B`.)*

### 2.3 Complete Expression Grammar (`Expr`) & Typing Rules (`P0.15`)

Every constructor below appears verbatim in the Lean 4 `inductive Expr` (`CrlAst.lean`, §3.2), in `packages/crl-ref/src/ast.ts` and in `crates/crl-interpreter/core/src/ast.rs`: there are zero omitted productions or prose-only extensions:

```text
Expr ::=
  -- Literals & Bindings
  | LitBool(b : Bool)
  | LitU64(n : U64)
  | LitU256(n : Nat)                                  -- checkExpr requires n < 2^256
  | LitBytes32(b32 : Bytes)                           -- checkExpr requires b32.size == 32
  | LitBytes(bs : Bytes, maxLen : Nat)                -- checkExpr requires bs.size <= maxLen <= 4096
  | Var(deBruijnIdx : Nat)
  | LetBind(e1 : Expr, body : Expr)                   -- e1 : T1 (value ty); body checked in T1 :: Γ

  -- Control Flow (all total, exhaustive, polymorphic over value types AND OutcomeTy)
  | Ite(cond : Expr, thenE : Expr, elseE : Expr)
  | MatchOption(scrutinee : Expr, noneE : Expr, someBody : Expr)
      -- scrutinee : Option(T); noneE : R; someBody checked in T :: Γ -> R (Var(0) = payload : T)
  | MatchVariant(scrutinee : Expr, branches : List Expr)
      -- scrutinee : Variant([(tag_0, T_0), ..., (tag_{k-1}, T_{k-1})])
      -- branches.length == k; EVERY branch_i checked in T_i :: Γ -> R (Var(0) = payload : T_i)

  -- Constructors & Projections
  | NoneOf(innerTy : Ty)                              -- value ty, checkType(Option(innerTy))
  | SomeOf(e : Expr)                                  -- e : T (value ty) -> Option(T)
  | MkRecord(ty : Ty, fields : List Expr)
      -- EXPLICIT record type annotation `ty = Record([(k_0, T_0), ..., (k_{m-1}, T_{m-1})])`
      -- checkType(ty); fields.length == m; each fields[i] : T_i
  | GetField(recE : Expr, fieldIdx : Nat)             -- recE : Record(fs), fieldIdx < fs.length -> fs[fieldIdx].2
  | MkVariant(variantTy : Ty, tagIdx : Nat, payloadE : Expr)
      -- variantTy = Variant(cs); checkType(variantTy); tagIdx < cs.length; payloadE : cs[tagIdx].2
  | EmptyVec(elemTy : Ty, maxLen : Nat)               -- checkType(Vec(elemTy, maxLen))
  | VecLen(vecE : Expr)                               -- Vec(T, N) -> U64
  | VecGet(vecE : Expr, idxE : Expr)                  -- Vec(T, N) × U64 -> Option(T)

  -- Bounded Iteration (ONLY looping construct in CRL)
  | Fold(vecE : Expr, initE : Expr, stepBody : Expr)
      -- vecE : Vec(T, maxLen), initE : Acc (value ty)
      -- stepBody checked in T :: Acc :: Γ -> Acc (Var(0) = elem : T, Var(1) = acc : Acc)
      -- nesting depth <= MAX_FOLD_NESTING (3)

  -- Equality, Ordering & Short-Circuit Boolean Logic
  | Eq(a : Expr, b : Expr)                            -- a, b : T (same value ty) -> Bool
  | Lt(a : Expr, b : Expr)                            -- a, b : U64 OR both U256 -> Bool
  | Le(a : Expr, b : Expr)                            -- a, b : U64 OR both U256 -> Bool
  | Not(a : Expr)                                     -- Bool -> Bool
  | And(a : Expr, b : Expr)                           -- Bool × Bool -> Bool (short-circuiting)
  | Or(a : Expr, b : Expr)                            -- Bool × Bool -> Bool (short-circuiting)

  -- Checked Arithmetic (never traps; returns Option(same IntTy))
  | AddChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same)
  | SubChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same) (None on underflow)
  | MulChecked(a : Expr, b : Expr)                    -- U64/U256 -> Option(same) (None on overflow)
  | DivFloor(a : Expr, b : Expr)                      -- U64/U256 -> Option(same) (None if b == 0)
  | MulDivFloor(a : Expr, b : Expr, denom : Expr)     -- exact unbounded (a * b) / denom -> Option(same)
  | WidenU64ToU256(e : Expr)                          -- U64 -> U256 (lossless)

  -- Cryptography, Canonical Encoding & Bounded Datum Decoding
  | Sha256(bytesE : Expr)                             -- Bytes(N) or Bytes32 -> Bytes32
  | EncodeCanonical(e : Expr)
      -- e : T (value ty) with STATIC check `maxSerializedSize(T) <= 4096`
      -- returns `Bytes(maxSerializedSize(T))` encoded in Strict Ledger CBOR
  | DecodeDatum(targetTy : Ty, bytesE : Expr)
      -- EXPLICIT production: targetTy is value ty with checkType(targetTy) & maxSerializedSize(targetTy) <= 4096
      -- bytesE : Bytes(N) -> Option(targetTy) (Strict Ledger CBOR decode + canonical round-trip check)

  -- Read-Only TransitionContext Inspection
  | CtxTarget                                         -- -> TargetView (Grant | Input | OutputInit | ResourceDelta | Revocation | Withdrawal)
  | CtxRedeemer                                       -- -> program.redeemerTy (from TransitionContext.redeemerVal)
  | CtxInputs                                         -- -> Vec(ObjectView, 32)
  | CtxRefInputs                                      -- -> Vec(ObjectView, 32)
  | CtxOutputs                                        -- -> Vec(OutputView, 32)
  | CtxResourceDeltas                                 -- -> Vec(ResourceDeltaView, 16)
  | CtxSigners                                        -- -> Vec(Bytes32, 16)
  | CtxHasCap(principalE : Expr, capTagE : Expr)      -- Bytes32 × Bytes(64) -> Bool (membership in ctx.caps)
  | CtxEffectiveTimeMs                                -- -> U64 (the fact's effectiveTimeMs = signed authorTime)
  | CtxAuthorityCutMs                                 -- -> U64 (the intent's authorityCutMs: the authority domain's final cut, author time ms)
  | CtxLogId                                          -- -> Bytes32
  | CtxDomainIdHash                                   -- -> Bytes32
  | CtxTxId                                           -- -> Bytes32
  | CtxPlanId                                         -- -> Bytes32 (Spec 03 §2.1)
  | CtxProgramRef                                     -- -> Bytes32 (the digest of the program being run)
  | CtxImports                                        -- -> Vec(ImportView, 8)
  | CtxStatements                                     -- -> Vec(StatementView, 16)
  | CtxActs                                           -- -> Vec(ActView, 16)
  | CtxAccounts                                       -- -> Vec(AccountView, 64)

  -- Terminal Outcome (ONLY valid at type OutcomeTy)
  | Accept                                            -- -> OutcomeTy
  | Reject(code : U32)                                -- -> OutcomeTy
```

#### Selected Typing Judgment Rules (`Γ; P ⊢ e : τ`)

* **Value-type discipline (`isValueTy`):** `LetBind` requires `Γ; P ⊢ e1 : τ₁` with `isValueTy τ₁ = true`, and `τ₁ :: Γ; P ⊢ body : τ₂` (where `τ₂` may be a value type or `OutcomeTy`). `SomeOf`, `MkRecord`, `MkVariant`, `EmptyVec`, `Fold` (both element and accumulator), `Eq`, `EncodeCanonical`, and `DecodeDatum` all require `isValueTy = true`. Thus `OutcomeTy` can never escape into data values.
* **Branching into `OutcomeTy`:** `Ite`, `MatchOption`, and `MatchVariant` allow any common result type `R : Ty` (including `R = OutcomeTy`), provided every branch has exact type `R`.
* **Exact `MatchVariant` payload binding:** If `Γ; P ⊢ scrut : Variant([(tag_0, T_0), ..., (tag_{k-1}, T_{k-1})])`, then `branches.length == k` and for every `i < k`, `T_i :: Γ; P ⊢ branches[i] : R` — inside `branches[i]`, `Var(0)` is unconditionally bound to the matched variant's payload of type `T_i` (shifting outer bindings by `+1`).
* **Explicit `MkRecord` type annotation:** `MkRecord(ty, fields)` carries `ty = Record(fs)` explicitly so the record's canonical sorted field labels and types are locally determined without bidirectional type inference.
* **Statically bounded `EncodeCanonical`:** `Γ; P ⊢ e : T`, `isValueTy T = true`, and `maxSerializedSize(T) ≤ 4096` ⇒ `Γ; P ⊢ EncodeCanonical(e) : Bytes(maxSerializedSize(T))`. No runtime truncation or overflow is possible.
* **Explicit `DecodeDatum`:** `isValueTy targetTy = true`, `checkType(targetTy) = ok`, `maxSerializedSize(targetTy) ≤ 4096`, and `Γ; P ⊢ bytesE : Bytes(N)` ⇒ `Γ; P ⊢ DecodeDatum(targetTy, bytesE) : Option(targetTy)`. At runtime, `DecodeDatum` decodes Strict Ledger CBOR, checks canonical re-encoding equality and exact schema conformance to `targetTy`, and returns `Some(v)` or `None` (never traps).

### 2.4 Built-In Context Record Views & `OutputInit` Semantics (`P0.8`, `P0.15`)

All built-in views use canonical UTF-8 sorted field names and variant tags, and mirror [Spec 03 §1.4 & §2.1](03-RESOURCES-AND-AUTHORITY.md) without erasing any authority-bearing or resource-bearing field:

```text
type UnitTy = Record { _unit : Bool }

type ResourceEntryView = Record {
  amount     : U256,             -- the amount, or the number of units; > 0
  resourceId : Bytes32,
  units      : Vec(Bytes32, 16), -- empty for a fungible resource
}

-- Canonical 4-variant OwnershipGuard matching Spec 03 §1.4 (UTF-8 sorted tags)
type OwnershipView = Variant {
  Immutable         : UnitTy,
  OwnedByPredicate  : Record { checkOnInit : Bool, paramsDigest : Bytes32, predicateRef : Bytes32 },
  OwnedByPrincipal  : Bytes32,
  SharedByPredicate : Record { domainIdHash : Bytes32, paramsDigest : Bytes32, predicateRef : Bytes32 },
}

-- Canonical ProposedIdentity matching Spec 03 §2.1 (UTF-8 sorted tags)
type ProposedIdentityView = Variant {
  Fresh     : UnitTy,
  Successor : U64,          -- inputIndex into CtxInputs
}

-- Exact invocation target matching Spec 03 §2.2 RequiredPredicates (UTF-8 sorted tags)
type TargetView = Variant {
  Grant         : U64,      -- proposedOutputs[idx], a capability granted in the name of a guarded object
  Input         : U64,      -- consumedInputs[idx] (consume mode)
  OutputInit    : U64,      -- proposedOutputs[idx] (init mode)
  ResourceDelta : U64,      -- resourceDeltas[idx] (mint/burn policy mode)
  Revocation    : U64,      -- revocations[idx], in the name of a guarded object
  Withdrawal    : U64,      -- withdrawals[idx], from the account of a guarded object
}

type ProvenanceView = Record {
  createdTxId        : Bytes32,
  originDomainIdHash : Bytes32,
  originLogId        : Bytes32,
}

type ObjectView = Record {
  datumBytes    : Bytes(4096),
  datumHash     : Bytes32,
  hasCapability : Bool,     -- explicit capability flag (never silently erased)
  objectId      : Bytes32,
  ownership     : OwnershipView,
  provenance    : ProvenanceView,
  resources     : Vec(ResourceEntryView, 16),
  version       : U64,
}

type OutputView = Record {
  allocatedTo   : Option(U64),   -- the predicate-guarded input it settles (Spec 03 §2.4)
  datumBytes    : Bytes(4096),
  datumHash     : Bytes32,
  hasCapability : Bool,
  identity      : ProposedIdentityView,
  objectId      : Bytes32,  -- post-hash materialized ObjectId (Spec 03 §2.1, zero circularity)
  ownership     : OwnershipView,
  resources     : Vec(ResourceEntryView, 16),
  version       : U64,      -- 0 for Fresh; prev.version + 1 for Successor
}

type ResourceDeltaView = Record {
  authorizingCapObjectId : Option(Bytes32),   -- none for the defining transition's mint
  direction              : Variant { Burn : UnitTy, Mint : UnitTy },
  entry                  : ResourceEntryView,
}

-- A statement the intent names; the kernel verified every signature (Spec 03 §2.1)
type StatementView = Record {
  digest  : Bytes32,
  payload : Bytes(4096),
  signers : Vec(Bytes32, 16),
  typeId  : Bytes32,
}

-- One use of an ActCap the kernel accepted (Spec 03 §1.5)
type ActView = Record {
  amount         : U256,
  boundDigest    : Option(Bytes32),
  grantor        : Bytes32,
  holder         : Option(Bytes32),   -- none when a predicate holds the capability
  scope          : Bytes(64),
  target         : TargetView,
  targetObjectId : Option(Bytes32),
}

-- One account the transition touches (Spec 03 §1.3): first those withdrawn from, in the intent's order,
-- then the others in the order outputs first pay into them
type AccountView = Record {
  balance    : Option(U256),     -- what the account held before the transition; none where it is only paid into and is no guarded object's
  object     : Option(Bytes32),  -- the guarded object, read or consumed here, whose account this is
  owner      : Bytes32,          -- a principal, or an object's `objectPrincipal`
  paidIn     : U256,             -- what the outputs add
  resourceId : Bytes32,
  takenOut   : U256,             -- what the withdrawal takes; 0 when there is none
}

-- What another ledger's state shows, as a committee attested it (Spec 06 §1.4)
type ImportView = Record {
  committee          : Bytes32,     -- the hash of the committee that signed; the predicate judges whether to believe it
  configured         : Bool,        -- whether the log's authority named this ledger and committee
  importId           : Bytes32,
  row                : Variant {
    Account : Record { balance : U256, owner : Bytes32, resourceId : Bytes32 },
    Object  : ObjectView without provenance,
    Unused  : Record { actor : Bytes32, importId : Bytes32 },   -- nobody used that import there for that actor
  },
  sourceDomainIdHash : Bytes32,
  sourceLogId        : Bytes32,
  stateRoot          : Bytes32,
  target             : TargetView,  -- the predicate run that acts on it; a predicate ignores imports for others
  throughMs          : U64,         -- the cut of the source's log it was attested at
}
```

#### Exact Invocation Entry, `CtxTarget`, `CtxRedeemer` & `OutputInit` Semantics

Each `CRL` `Program` declares `(version, datumTy, redeemerTy, body)` where `body` type-checks to `OutcomeTy` in initial environment `[redeemerTy, datumTy]` (`Var(0) = redeemer`, `Var(1) = targetDatum`; `CtxRedeemer` also evaluates directly to `ctx.redeemerVal : redeemerTy`).

The kernel builds the context (`predicateContext`, `packages/ledger-program/src/view.ts`) and decodes the target's datum and redeemer before any evaluation. A datum that does not decode as `prog.datumTy` refuses with `predicate:bad_datum`; a redeemer that does not decode as `prog.redeemerTy` with `predicate:bad_redeemer`. Neither reaches the interpreter. The target datum is:

1. **`TargetView.Input(inIdx)` (consume mode):** `inputs[inIdx].datum`.
2. **`TargetView.OutputInit(outIdx)` (output-initialization mode):** the materialized `outputs[outIdx].datum`. Invoked whenever `proposedOutputs[outIdx].ownership` is `sharedByPredicate`, or `ownedByPredicate` with `checkOnInit === true` (Spec 03 §2.2). There is no consumed self object; the predicate inspects `CtxTarget` and `VecGet(CtxOutputs, outIdx)` to verify the new object's guard, resources, `hasCapability` and creation authorization (for example the escrow's `Lock`, §6).
3. **`TargetView.ResourceDelta(deltaIdx)` (issuance/burn policy mode):** always `encodeLedgerCbor(UnitTy value)`; a policy program must declare `datumTy = UnitTy`. Invoked when the delta's `ResourceDescriptor.policyPredicateRef !== null`.
4. **`TargetView.Withdrawal(idx)` (account mode):** the datum of the object whose account pays, whether the transition reads or consumes it. `CtxAccounts` begins with the withdrawals in the same order, so `VecGet(CtxAccounts, idx)` is the account it judges. Invoked once for each withdrawal from the account of a guarded object (Spec 03 §1.3).
5. **`TargetView.Grant(outIdx)` and `TargetView.Revocation(idx)`:** the datum of the guarded object in whose name the capability is granted or revoked (Spec 03 §2.2).

`CtxRefInputs` is the objects among the read-only references, for every predicate alike. `CtxStatements` and `CtxActs` hold only what the kernel has verified, so a predicate never checks a signature. `CtxHasCap` reads the roles in the binding config. A module decides what a statement type or a scope means; the kernel gives them no meaning. `CtxProgramRef` lets a program recognise its own guard on another object.

At the interpreter boundary (`evalProgram` with a redeemer, and `crl-interpreter.wasm`), the request carries the redeemer bytes as well as `redeemerVal`; the interpreter refuses (`type:mismatch`) unless the bytes are the canonical encoding of `redeemerVal`, and checks the program and context types before charging any step.


### 2.5 Explicitly Excluded from `CRL` v1

To keep the formal core small, parallelizable, and immune to reentrancy:
1. **No synchronous mutable subcalls** — multi-party workflows compose at the `TransitionIntent` level, where every state-derived predicate inspects the exact same frozen post-hash `TransitionContext`.
2. **No mutable callbacks or read-only reentrancy** — predicates never observe partially mutated state.
3. **No dynamic code loading or higher-order closures** — every predicate is a closed `CRL` AST pinned by `programRef` in CAS.
4. **No ambient state reads** — predicates read only `TransitionContext` (`inputs`, `refInputs`, `outputs`, `resourceDeltas`, `imports`, `statements`, `acts`, `accounts`, `signers`, and `caps`).
5. **No unbounded recursion or `while` loops** — every iteration is a `Fold` over a finite `Vec(T, maxLen)`.

---

## 3. Structurally Total Lean 4 Semantics, Exact Cumulative Cost & Fixed Interpreter

### 3.1 Three Strictly Separated Semantic & Resource Layers (`P0.15`)

1. **Layer A — Total evaluator.** `evalExpr` / `evalProgram` in `formal/lean/ChronologLedger/CrlEval.lean`, `packages/crl-ref/src/eval.ts`, and `crates/crl-interpreter/src/eval.rs`. There is no evaluation fuel parameter: the Lean evaluator compiles a checked program (`checkProgram`, `CrlAst.lean`) into a `Plan` by recursion on the checked tree's depth, and folds run over finite vectors.
2. **Layer B — Exact cumulative cost.** `stepCostExpr`, `staticMaxSteps` and `staticMaxScratchBytes` (`CrlEval.lean`; `packages/crl-ref/src/ast.ts` and `eval.ts`). The Lean plan carries its cost in its type (`Measured α limit`, a step count with a proof that it is at most `limit`), so `step_cost_sound` (`CrlEval.lean`) proves `stepCostExpr ctx env checked ≤ staticMaxSteps checked` by construction. A binding admits only programs whose static bounds fit (`checkProgram`, §2.2). The cost of an evaluation is its **steps**; a predicate's `fuelLimit` caps it. A transition's fuel is what it counts beforehand and the steps of its predicates ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)).
3. **Layer C — Operational metering.** Statement fuel bounds the abstract step model only. Chronolog's fold separately meters each fact against its domain's `factFuel` (5,000,000 for the ledger), charging one fuel per 10,000 WASM instructions of any `chronolog:wasm` call (§5.1).

### 3.2 Lean 4 Model and Cost Semantics (`formal/lean/ChronologLedger/`)

* `CrlAst.lean` declares `Ty` and `Expr` with exactly the constructors of §2.1 and §2.3 (lowerCamelCase: `litBool` … `reject`), `Program { version, datumTy, redeemerTy, body }`, the views of §2.4 (`objectTy`, `outputTy`, `targetTy`, …), `checkType`, `checkProgram`, and the canonical program encoding (`Program.encode`, `chronolog-crl-ast/v2`) with its CAS leaf digest `Program.ref` (the same digest as crl-ref's `programRef`).
* `CrlEval.lean`: a value is its schema-checked canonical CBOR tree (`Val := CborVal`). `TransitionContext` has the fields `target`, `redeemerVal`, `targetDatumVal`, `logId`, `domainIdHash`, `txId`, `planId`, `programRef`, `authorityCutMs`, `effectiveTimeMs`, `inputs`, `refInputs`, `outputs`, `resourceDeltas`, `signers`, `caps`, `imports` (the same fields as crl-ref's `TransitionContext`). `evalProgram p ctx` returns `.typeErr` unless `checkProgram p` succeeds and `checkContext p ctx` holds, then evaluates under `[ctx.redeemerVal, ctx.targetDatumVal]`.
* `Escrow.lean`: the escrow as an ordinary program, node for node the tree the kit builds (`packages/kit/src/escrow.ts`); `golden-vectors.test.ts` compares its bytes and its reference with `ESCROW_REF`. `CrlSound.lean` reads accepted programs back, and `EscrowProofs.lean` proves what a settled escrow paid (§6.3).
* `Vault.lean`: the vault's guard, the same way (`packages/kit/src/bridge.ts`), compared in the same test; `Checked.lean`: the guards of checked vaults, their posts and requests (Spec 07).

Not proved: type safety (that a checked program on a checked context never returns `.typeErr`) and the scratch bound. Both are obligations.

The cost semantics, as all three implementations charge it (crl-ref's `interpret` charges 1 per node, 6 for `mulChecked`, 12 for `divFloor`, 16 for `mulDivFloor`, plus the extra work below). The block states the charge per construct; in `CrlEval.lean`, `stepCostExpr ctx env e` is the step count of the compiled plan, `((plan e).run ctx env).steps`, and `staticMaxSteps e` is the plan's `limit`:

```text
/-- Exact cumulative abstract step cost for executing `e` under `(ctx, env)`.
    Every subexpression and every fold iteration contributes additively. -/
def stepCostExpr (ctx : TransitionContext) (env : List Val) : Expr → Nat
  | .litBool _ | .litU64 _ | .litU256 _ | .litBytes32 _ | .litBytes _ _
  | .var _ | .noneOf _ | .emptyVec _ _ | .accept | .reject _
  | .ctxTarget | .ctxRedeemer | .ctxInputs | .ctxRefInputs | .ctxOutputs
  | .ctxResourceDeltas | .ctxSigners | .ctxEffectiveTimeMs | .ctxAuthorityCutMs
  | .ctxLogId | .ctxDomainIdHash | .ctxTxId | .ctxPlanId | .ctxProgramRef | .ctxImports
  | .ctxStatements | .ctxActs | .ctxAccounts => 1
  | .letBind e1 body =>
      let c1 := stepCostExpr ctx env e1
      match evalExpr ctx env e1 with
      | .ok v1 => 1 + c1 + stepCostExpr ctx (v1 :: env) body
      | _      => 1 + c1
  | .ite cond t e =>
      let cc := stepCostExpr ctx env cond
      match evalExpr ctx env cond with
      | .ok (.vBool true)  => 1 + cc + stepCostExpr ctx env t
      | .ok (.vBool false) => 1 + cc + stepCostExpr ctx env e
      | _                  => 1 + cc
  | .matchOption scrut noneE someBody =>
      let cs := stepCostExpr ctx env scrut
      match evalExpr ctx env scrut with
      | .ok .vNone     => 1 + cs + stepCostExpr ctx env noneE
      | .ok (.vSome v) => 1 + cs + stepCostExpr ctx (v :: env) someBody
      | _              => 1 + cs
  | .matchVariant scrut branches =>
      let cs := stepCostExpr ctx env scrut
      match evalExpr ctx env scrut with
      | .ok (.vVariant idx payload) =>
          match branches[idx]? with
          | some br => 1 + cs + stepCostExpr ctx (payload :: env) br
          | none    => 1 + cs
      | _ => 1 + cs
  | .someOf e | .getField e _ | .mkVariant _ _ e | .vecLen e | .not e | .widenU64ToU256 e =>
      1 + stepCostExpr ctx env e
  | .mkRecord _ fields =>
      1 + fields.foldl (fun acc f => acc + stepCostExpr ctx env f) 0
  | .vecGet a b | .lt a b | .le a b
  | .addChecked a b | .subChecked a b =>
      1 + stepCostExpr ctx env a + stepCostExpr ctx env b
  | .mulChecked a b => 6 + stepCostExpr ctx env a + stepCostExpr ctx env b
  | .divFloor a b => 12 + stepCostExpr ctx env a + stepCostExpr ctx env b
  | .eq a b =>
      let ca := stepCostExpr ctx env a
      let cb := stepCostExpr ctx env b
      match evalExpr ctx env a, evalExpr ctx env b with
      | .ok va, .ok vb => 1 + ca + cb + valEqWork va vb
      | _, _           => 1 + ca + cb
  | .and a b =>
      let ca := stepCostExpr ctx env a
      match evalExpr ctx env a with
      | .ok (.vBool true) => 1 + ca + stepCostExpr ctx env b
      | _                 => 1 + ca
  | .or a b =>
      let ca := stepCostExpr ctx env a
      match evalExpr ctx env a with
      | .ok (.vBool false) => 1 + ca + stepCostExpr ctx env b
      | _                  => 1 + ca
  | .mulDivFloor a b d =>
      16 + stepCostExpr ctx env a + stepCostExpr ctx env b + stepCostExpr ctx env d
  | .sha256 bytesE =>
      let cb := stepCostExpr ctx env bytesE
      let blocks := match evalExpr ctx env bytesE with
        | .ok (.vBytes b)   => (b.size + 63) / 64 + 1
        | .ok (.vBytes32 _) => 1
        | _                 => 0
      1 + cb + blocks * 24
  | .encodeCanonical e =>
      let ce := stepCostExpr ctx env e
      let bytes := match evalExpr ctx env e with
        | .ok v => (encodeStrictLedgerCborVal v).size
        | _     => 0
      1 + ce + bytes
  | .decodeDatum _ bytesE =>
      let cb := stepCostExpr ctx env bytesE
      let bytes := match evalExpr ctx env bytesE with
        | .ok (.vBytes b) => b.size
        | _               => 0
      1 + cb + bytes * 2
  | .ctxHasCap pE tagE =>
      1 + stepCostExpr ctx env pE + stepCostExpr ctx env tagE + ctx.caps.length
  | .fold vecE initE stepBody =>
      let cv := stepCostExpr ctx env vecE
      let ci := stepCostExpr ctx env initE
      match evalExpr ctx env vecE, evalExpr ctx env initE with
      | .ok (.vVec xs), .ok initVal =>
          let rec loop : List Val → Val → Nat → Nat
            | [], _, total => total
            | x :: rest, acc, total =>
                let iterCost := 2 + stepCostExpr ctx (x :: acc :: env) stepBody
                match evalExpr ctx (x :: acc :: env) stepBody with
                | .ok nextAcc => loop rest nextAcc (total + iterCost)
                | _           => total + iterCost
          1 + cv + ci + loop xs initVal 0
      | _, _ => 1 + cv + ci
```

`staticMaxSteps` replaces runtime values with their static upper bounds (`maxLen` for `Fold`, `max` across branches for `Ite`/`MatchOption`/`MatchVariant`, `maxSerializedSize(ty)` for `Eq`/`Sha256`/`EncodeCanonical`/`DecodeDatum`, and `MAX_CAPS_SNAPSHOT` for `CtxHasCap`).

### 3.3 Canonical CAS Encoding (`chronolog-crl-ast/v2`) & the Interpreter (`crl-interpreter.wasm`)

A `CRL` program is stored as a canonical Strict Ledger CBOR array `['chronolog-crl-ast/v2', version, datumTy, redeemerTy, body]` (`encodeProgram` / `decodeProgram`, `packages/crl-ref/src/ast.ts`), the body as a pre-order stream of opcode tags and operands. **`programRef`** is the Chronolog CAS leaf hash `SHA-256(encodeUtf8LenPrefixed('chronolog/cas/v1') || 0x00 || encodeLedgerCbor([bstr(program), []]))`, never a raw content SHA-256.

**`crl-interpreter.wasm`** (`crates/crl-interpreter/`, about 1,400 lines of `#![no_std]` Rust):

* **Build:** `wasm32-unknown-unknown`, toolchain pinned by `rust-toolchain.toml` (1.94.1), `opt-level = "s"`, LTO, `panic = "abort"`, `-C target-feature=-simd128`, maximum memory 4 MiB. `scripts/check-crl-wasm.sh` builds it twice and checks the bytes reproduce; hosts pin `CRL_INTERPRETER_SHA256` (`packages/runtime/src/wasm-interpreter.ts`).
* **Float-free check:** `assertFloatFreeWasm` (`wasm-interpreter.ts`) rejects any float type or instruction, including in unreachable code, and any import (`float_forbidden`, `WASM imports forbidden`).
* **Imports:** none. SHA-256 and U256 arithmetic are inside the module.
* **Exports:** `memory`, `alloc(len) -> ptr`, `reset()`, `arena_status() -> u64` (bit 32: an allocation was refused; low 32 bits: arena high-water mark), `eval_crl(req_ptr, req_len) -> u64`, and `eval_crl_json(req_ptr, req_len) -> u64`. Results are packed `(ptr << 32) | len`. The arena is a fixed 2.75 MiB static region reset per call.
* **Request:** the Strict Ledger CBOR map `{ program, context, redeemer, fuelLimit }` (`encodeCrlRequest`, `packages/ledger-program/src/crl-call.ts`): the program array, the context array (`encodeTransitionContext`), the redeemer bytes, and the statement-fuel limit.
* **Response:** `{ ok, result, code, fuelUsed }`: `ok: true` with `result = { tag: 'accept' }` and `code = null`, or `ok: false` with `result = null` and `code` one of `predicate:rejected(<n>)`, `fuel:exhausted`, `type:mismatch`, `cbor:invalid`.
* **`eval_crl_json`** takes and returns the same bytes as a JSON string of lowercase hex, for `chronolog:wasm`'s `invokeJson`. TODO(upstream: a byte-ABI `chronolog:wasm` invoke that reports traps by kind; then call `eval_crl` and read `arena_status`).

**What a step takes.** Every step counts one unit of fuel or a few, whatever it does, so the interpreter has to make none much dearer than the others. A program is read once: names of fields and cases become numbers and every type is kept once, so a record's field is reached by its number and two types are compared by theirs. A value in the context is read when a program looks at it. Numbers are eight digits of 32 bits, and a division is Knuth's algorithm D. Products and quotients of 256 bits count more than one, and so does each block that is hashed (§3.2), so a unit of the dearest takes 435 WASM operations. `native-parity.test.ts` puts made-up programs to the module, to a native build and to Lean.

**Fault versus refusal** (`toRunResult`, `crl-call.ts`): accept and `predicate:rejected(n)` are outcomes; `fuel:exhausted` or arena exhaustion with `fuelUsed = fuelLimit` is `predicate:fuel_exhausted`; any other response, or a response claiming more fuel than the limit, is a `HostFaultError`. Through `chronolog:wasm`, a trap whose message is `unreachable` is arena exhaustion; Chronolog's own fuel or stack exhaustion ends the whole fact (`vm:fuel_exhausted`, `vm:stack_exhausted`) and is rethrown.

**Phase 3 designs (`CR-6`, `P0.16`), no code:** upstream `wasm-instrumentation.ts` injects float scratch locals; under `forbidFloats: true` (`profile: 'wasm-strict'`) the upstream validator and instrumenter must reject every float type and instruction in all sections (including dead code), emit no float scratch locals, re-validate the instrumented bytes, and key the instrumentation cache on `{ forbidFloats, instrumenterVersion, maxMemoryBytes, maxCallDepth }`. On Cloudflare `workerd`, which imports a precompiled `WebAssembly.Module` whose bytes cannot be re-hashed at runtime (`workerd-plugin.ts:42–68`), the interpreter and `nanoda-lean4.wasm` would be pinned by a signed static build manifest (`WasmArtifactManifest = { artifactId, profile: 'wasm-strict', sha256, toolchainVersion, instrumenterVersion, staticImportId }`) checked at bundle time.

### 3.4 Alignment with Spec 03's Six-Stage Kernel (`§4.5`)

Spec 04 defines no pipeline of its own. `CRL` runs inside Stage 5 of [Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)'s kernel, after syntax, signatures, reads and authority, and conservation. For each required predicate in order the kernel takes the program from the ledger's `programs` table or the transition's own additions, decodes the target datum and redeemer, builds the `TransitionContext` (at most 64 KiB encoded) and evaluates it under the redeemer's `fuelLimit` with the engine the binding config names. Every predicate must accept. Stage 6 commits; a rejection leaves the state unchanged.

---

## 4. Trusted On-Log Proof Verification (`nanoda-lean4.wasm`, `chronolog-proof-cert/v2`, Phase 3 / `CR-6`)

### 4.1 Honest Audit of Current Upstream `wasi-checker` (`P0.16`)

Inspecting upstream [`C/specs/lean/wasi-checker/src/main.rs:270–323`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs#L270-L323) reveals **three critical gaps** that make the current checker **unsound** for direct `CRL` AST binding without extension:

1. **Theorem-name-only checking:** `main.rs` checks `Some(Declar::Theorem { .. }) => checked.push(req.clone())` — it verifies only that a declaration with the requested name is *some* theorem, **never checking its proposition**! A type-correct `theorem release_safe : True := trivial` passes upstream verification today.
2. **Unauthenticated string literal checks:** `main.rs` compares raw string literals (`semanticsHash`), which an attacker can copy into an export containing a completely different spoofed `CRL.evalProgram` definition (and which also rejects constant references such as `def semanticsHash := CRL.SEMANTICS_EXPORT_SHA256`).
3. **Closed JS-only certificate schema:** [`C/packages/records/src/verification-objects.ts:85–95,268–295`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts#L85-L95) enforces a closed JS Stage-A `chronolog-proof-cert/v1` shape (`srcRef`, `contractHash`, `bodyHash`). Overloading `v1` with incompatible `CRL` fields breaks existing validators.

### 4.2 Extended Trusted Verifier Acceptance Relation (Phase 3 / `CR-6`)

To close `P0.16` cleanly, Phase 3 (`CR-6`) upgrades `specs/lean/wasi-checker/` (`nanoda-lean4.wasm`) so the **trusted verification boundary** establishes all six properties together before accepting a `CRL` proof certificate:

```text
Trusted Acceptance Relation: verifyCrlProofCert(domainPolicy, cert, leanExportBytes, programAstBytes)
  1. Pinned Semantic Environment Check
       • The exact compiled declaration graph & digest of `ChronologLedger.CRL` (`CrlAst`, `CrlEval`)
         is compiled into / pinned inside `nanoda-lean4.wasm`.
       • Every referenced declaration in the `ChronologLedger.CRL.*` namespace inside `leanExportBytes`
         MUST match the pinned semantic environment identically (never trusted via a string literal!).
  2. Canonical AST Extraction & CAS Hash Binding (Inside Trusted Checker)
       • Locate `Chronolog.Verified.<contractName>.program` in the checked export environment and
         verify its exact type is `ChronologLedger.CRL.Program`.
       • Quote / extract the closed constructor AST term directly inside the trusted checker into
         canonical `chronolog-crl-ast/v2` Strict Ledger CBOR bytes.
       • Verify byte-for-byte equality with `programAstBytes` AND verify
         `computeCasNodeHash(programAstBytes) === cert.target.programRef`.
  3. Exact Policy-Supplied Theorem Proposition Equality
       • The DOMAIN POLICY (NEVER the certificate!) supplies the required list of
         `(theoremName, expectedPropTemplate(program))` obligations for the domain's contract class.
       • For each required obligation, `nanoda-lean4.wasm` constructs `expectedPropTemplate(program)`
         over the checked `program` constant and verifies exact structural/definitional equality
         against the theorem's verified Lean type in the export.
       • A certificate can NEVER weaken, omit, or substitute its own theorem propositions.
  4. Exact Axiom Allowlist with Authenticated Axiom Types
       • Compute the transitive axiom closure of `program` and every required theorem.
       • Unconditionally forbid `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.
       • Permit only the policy's allowed subset (default: `[]`, or at most `['propext', 'Quot.sound',
         'Classical.choice']`), AND verify each allowed axiom's declared Lean type equals the pinned
         standard Lean 4 kernel axiom type (preventing spoofed axioms sharing a standard name).
  5. Program Static Bounds Check
       • Verify `CRL.checkProgram(extractedAst) = .ok bounds` with `bounds.maxSteps <= domainPolicy.maxSteps`
         and `bounds.maxScratchBytes <= domainPolicy.maxScratchBytes`.
  6. Matching Deployed Interpreter Profile
       • Verify `cert.target.interpreterProfile === domainPolicy.interpreterProfile` (e.g., `'crl-wasm-strict/v1'`)
         and matches the statically pinned `WasmArtifactManifest`.
```

### 4.3 Versioned `chronolog-proof-cert/v2` Schema (`P0.16`, `CR-6`)

Instead of overloading closed `chronolog-proof-cert/v1`, Phase 3 (`CR-6`) defines a clean, versioned **`chronolog-proof-cert/v2`** with an explicit discriminated `target` union:

```ts
export type ProofCertTargetV2 =
  | {
      readonly kind: 'js-stage-a'
      readonly srcRef: CasRef                   // legacy QuickJS source reference
      readonly contractHash: Bytes32
      readonly bodyHash: Bytes32
    }
  | {
      readonly kind: 'crl-ast'
      readonly semanticsEnvDigest: Bytes32      // pinned ChronologLedger.CRL env digest (checked against built-in pin!)
      readonly interpreterProfile: 'crl-wasm-strict/v1'
      readonly programRef: CasRef               // canonical chronolog-crl-ast/v2 CAS node hash
      readonly contractName: string             // namespace Chronolog.Verified.<contractName>
      readonly obligationProfileId: string      // names the domain-policy obligation profile; policy supplies actual props!
    }

export interface ProofCertV2Node {
  readonly format: 'chronolog-proof-cert/v2'
  readonly target: ProofCertTargetV2
  readonly leanExportRef: CasRef                // cas:sha256-... of lean4export artifact
  readonly declaredAxioms: readonly string[]    // subset of policy allowlist; re-computed & type-checked by nanoda
  readonly declaredTheorems: readonly string[]  // must cover EVERY theorem required by domainPolicy(obligationProfileId)
}
```

### 4.4 Three Clean Verification Governance Modes

A domain's binding admission policy (`CR-6`) separates three orthogonal verification modes (decoupling direct proof verification from legacy `requires_builders_and_seals_sealed`):

| Mode | Policy Name | Who Runs Extended `nanoda-lean4.wasm`? | Trust & Recovery Model | Best Fit |
| :--- | :--- | :--- | :--- | :--- |
| **Mode 1** | `direct-nanoda` | **Every replica deterministically** inside binding activation (statically bundled `nanoda-lean4.wasm`, metered by the fact's fuel). | **Zero committee trust, zero challenge window, zero `$builders` dependency.** Missing/invalid cert or mismatched proposition rejects deterministically (`crl:proof_invalid`). | Constitutional `CRL` predicates (the escrow, transfers, issuance rules). |
| **Mode 2** | `committee-attested` | Pinned verification committee attests `(programRef, certRef, semanticsEnvDigest, obligationProfileId)` via ML-DSA-65 quorum; any replica may re-verify locally. | Committee liveness + independent re-verifiability; avoids heavy Lean exports on constrained edge devices. | Larger multi-module proofs or mobile-first consumer domains. |
| **Mode 3** | `challengeable-derivation` | Optimistic verifier publishes `chronolog-drv/v2`; challengers dispute within bounded window via sealed challenge handler. | Optimistic dispute model (`requires_challenge_handler_sealed` applies *strictly* to Mode 3). | Heavy property suites, TLA+ models, or QuickJS reducers. |

### 4.5 Meaningful Non-Vacuous Proof Obligations (`P0.15`)

Vacuous statements such as `∀ ctx d r, ∃ o, evalProgram prog ctx d r = o` (trivially satisfied by an interpreter that always rejects!) are **explicitly forbidden** as verification obligations. Every `CRL` economic contract profile supplied by domain policy requires five meaningful, non-vacuous theorem classes checked by exact proposition equality:

1. **`wellTypedAndBounded`:** `∃ bounds, CRL.checkProgram program = .ok bounds ∧ bounds.maxSteps ≤ DOMAIN_MAX_STEPS ∧ bounds.maxScratchBytes ≤ DOMAIN_MAX_SCRATCH`.
2. **`noTypeErrAndCostSound`:** For every well-typed `ctx`, `∃ o : Outcome, CRL.evalProgram program ctx = .done o ∧ CRL.stepCostExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] program.body ≤ bounds.maxSteps` (rules out internal semantic guards / `.typeErr` and establishes the cumulative cost bound).
3. **`relationalEquivalence`:** `∀ ctx, CRL.evalProgram program ctx = .done .accept ↔ ContractSpecRelation ctx` — exact **`↔` equivalence** to an independently stated mathematical transition relation (simultaneously proving soundness AND ruling out trivially-rejecting predicates!).
4. **`validTransitionsAccepted`:** Constructive acceptance theorems proving canonical valid instances of every supported transition mode (`Init`, `Release`, `Refund`) return `.done .accept`.
5. **`invalidClassesRejected`:** Explicit rejection theorems proving specific adversarial transition classes return `.done (.reject expectedCode)` — for the escrow, mandatorily including **two escrows, one payout**, **locked/encumbered beneficiary output**, **post-deadline release**, and **premature unauthorized refund** (§6.3).

---

## 5. Coexistence with QuickJS-NG & Future Rust/Aeneas Path

### 5.1 Two Complementary Execution Tiers Inside One Chronolog Runtime

`CRL` does not replace QuickJS-NG, SQLite-CAS, or `@chronolog/datalog`. Applications assign each domain the agreement and assurance it needs:

```text
┌────────────────────────────────────────────────┐      ┌──────────────────────────────────────────────────┐
│ Collaborative Domain (`collab`)                │      │ Resource Domain (`escrow`)                       │
│ • Ordering: authored order (offline-first)     │      │ • Ordering: authored order, anchor finality      │
│ • Runtime: QuickJS-NG + SQLite-CAS + Datalog   │      │ • Runtime: QuickJS ledger reducer + CRL engine   │
│ • UI: `createLiveView` + per-domain evidence   │      │ • State: ledger topic JSON (Spec 03 §1.3)        │
│ • Commitment: the page log's state root        │      │ • Commitment: the page log's state root          │
└───────────────────────┬────────────────────────┘      └────────────────────────┬─────────────────────────┘
                        │                                                        │
   1. Offline edits converge; parties sign                     2. A signed `TransitionIntent` funds the escrow
      the agreement statement (its digest)    ────────────────▶ bound to that digest
                                                                                 │
   3. Later edits to `collab` change only                      4. The escrow becomes final under its anchor
      `collab`'s topics; the escrow datum and                     policy; its effect was released in
      the `escrow` ledger topic are untouched     ◀────────────── the same fact (Spec 03 §1.3)
```

* **Zero shared mutable state:** A `CRL` predicate never reads a QuickJS domain's tables; it reads the verified statements, referenced objects and other context of the signed `TransitionIntent`.
* **Per-domain evidence (`CR-5`):** UI views keep the evidence of each domain separate and never collapse mixed-domain evidence into one verdict (Spec `01`).
* **One fold, two programs:** the escrow domain's `ledger` topic is bound to a pinned QuickJS module, the bundled kernel (`bundleLedgerReducer`, `packages/ledger-program/src/bundle.ts`); the `effects` topic to the closed `chronolog/effects` program. Chronolog's fold runs them per fact in authored order; the ledger has no fold engine of its own ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).
* **Predicate engine (`LedgerProgramConfig.predicates`, `packages/ledger-program/src/reducer.ts`):** the signed binding config chooses `'reference'` (crl-ref's evaluator, bundled into the reducer and run inside QuickJS) or `'wasm'` (the pinned `crl-interpreter.wasm`, named by `config.crl`, called through `chronolog:wasm` `invokeJson` with `eval_crl_json`, `crlViaInvokeJson` in `crl-call.ts`). `CRL_INTERPRETER_SHA256` (`packages/runtime/src/wasm-interpreter.ts`) pins the interpreter. `LedgerSession` binds `'wasm'`.
* **Ordered execution (`P0.9`):** owned and shared objects in ledger domains execute in authored order and count once in the domain's final prefix (Spec 03 §3).

### 5.2 Future Secondary Frontend: `no_std` Rust + `Charon`/`Aeneas` (Post-Phase 4)

Once Phases 0–4 validate `CRL` on real workloads, an optional secondary Rust developer frontend may compile a restricted pure `no_std` Rust DSL (`#[crl_predicate]`) directly to `chronolog-crl-ast/v2` AST bytes (preserving zero dynamic WASM compilation and the exact same `crl-interpreter.wasm` + `nanoda-lean4.wasm` path). Any separate `wasm-strict` compiled-Rust extension remains strictly gated behind an explicit compiler-correspondence admission policy and is never conflated with direct `CRL` AST proofs.

---

## 6. Worked Example: Escrow

Escrow is a module of `@chronolog-ledger/kit` ([Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md) has its rules and codes). It shows how a module is built: a datum type, a redeemer type, and one predicate over what the kernel verified. Nothing in the kernel names it.

### 6.1 Types

```text
type EscrowDatum = Record {
  agreement  : Bytes32,           -- digest of the signed statement
  arbiter    : Option(Bytes32),
  asset      : ResourceEntryView, -- an amount or units
  buyer      : Bytes32,
  deadlineMs : U64,
  seller     : Bytes32,
}
type EscrowAgreement = Record {   -- the statement's payload: the same terms, and the document they stand for
  arbiter, asset, buyer, deadlineMs, seller, documentDigest : Bytes32,
}
type EscrowRedeemer = Variant { Lock : UnitTy, Refund : UnitTy, Release : UnitTy }
```

### 6.2 The Predicate

Modules are written with the kit's typed builder (`packages/kit/src/dsl.ts`), which produces an ordinary checked `Program`. The program is what is signed, stored and proved about; the builder is only a way to write it. The whole of escrow's logic (`packages/kit/src/escrow.ts`):

```ts
const agreed = d => tx.statements.any(s => and(s.get('digest').eq(d.get('agreement')), s.get('typeId').eq(id(ESCROW_AGREEMENT)),
  s.get('signers').contains(d.get('buyer')), s.get('signers').contains(d.get('seller')),
  s.get('payload').decode(EscrowAgreementTy).has(a => /* every term of a equals d's */)))
const pays = (d, index, who) => allocated(index, o => and(paysTo(o, d.get(who)), holdsExactly(o, d.get('asset'))))

const lock = (d, index) => rules(
  [and(not(d.get('asset').get('amount').eq(u256(0n))), d.get('buyer').ne(d.get('seller')), tx.now.lt(d.get('deadlineMs')), signedBy(d.get('buyer'))), 1002],
  [agreed(d), 1003],
  [/* output `index` is fresh, shared, holds exactly the asset and carries no capability */, 1004])
const release = (d, index) => rules(
  [tx.now.lt(d.get('deadlineMs')), 1005],
  [or(signedBy(d.get('buyer')), d.get('arbiter').has(a => actsFor(a, 'escrow.release', d.get('asset').get('amount'), d.get('agreement')))), 1006],
  [pays(d, index, 'seller'), 1008])
const refund = (d, index) => rules(
  [or(d.get('deadlineMs').le(tx.now), signedBy(d.get('seller'))), 1007],
  [pays(d, index, 'buyer'), 1008])
```

* `rules` accepts when every condition holds, and otherwise refuses with the code of the first that does not.
* `allocated(index, test)` holds when at least one output is allocated to input `index` and every such output passes. Two escrows therefore need two payouts, and an escrow settles beside any other inputs.
* `actsFor(p, scope, amount, digest)` holds when `p` signed, or when someone used an `ActCap` that `p` granted for that scope, on this target, for that amount, and bound to that digest or to none.

Step and scratch bounds come from `checkProgram`; no count is estimated by hand.

### 6.3 Lean 4 Escrow Theorems and Remaining Obligations

`escrow_settles` (`EscrowProofs.lean`) is about whole transitions. In any accepted transition, with whatever other inputs, outputs and programs, an input the escrow program guards was settled in one of two ways, by the redeemer given for it:

* `Release`, with the effective time before the datum's deadline, and the payee is the datum's `seller`; or
* `Refund`, with the effective time at or after the deadline or the `seller` among the required signers, and the payee is the datum's `buyer`.

Either way at least one output is allocated to that input, and every output allocated to it is owned by the payee, carries no capability and holds exactly the datum's asset. With `allocation_unique` (Spec 03 §6.3), two escrows need two payouts. The theorem assumes that the ledger's program under the guard's reference is the escrow program. It does not say who authorized a `Release` (the buyer, the arbiter or a holder of the arbiter's `ActCap`), nor anything about `Lock`; the vectors cover both.

`CrlSound.lean` supplies the method: one lemma for each construct says what its parts gave when it gave a result, so acceptance of a concrete program becomes facts about the values it ran on. It works for any program.

The contract-proof obligations below are the Phase 3 design for on-log checking by the extended `nanoda-lean4.wasm` (§4.5): stated against the escrow's program and checked by exact proposition equality against domain-policy templates. None is stated in Lean in this form; `escrow_settles` above gives the direction from acceptance to what was paid:

1. `wellTypedAndBounded`: `checkProgram program` succeeds with bounds within the domain's limits.
2. `noTypeErrAndCostSound`: on every well-typed context, `evalProgram` returns `.done o`, within the static step bound.
3. `relationalEquivalence`: `evalProgram program ctx = .done .accept ↔ EscrowSpecRelation ctx d r` for an independently stated relation.
4. `valid_lock_accepted`, `valid_release_accepted`, `valid_refund_accepted`: canonical valid instances accept.
5. `two_escrows_one_payout_rejected`, `locked_beneficiary_output_rejected`, `expired_release_rejected`: the adversarial classes reject at the CRL level.
6. A non-interference statement: contexts that agree on target, redeemer, datum, `logId`, `domainIdHash`, `effectiveTimeMs`, inputs, outputs, deltas, signers, statements, acts and caps give the same outcome. (Edits to a sibling collaborative domain do not change `escrow`'s `TransitionContext` at all: the context holds only the ledger transition and its fact's attachments. `transition_stays_home` proves the ledger-level counterpart.)

### 6.4 Phase-Aligned Conformance & Verification Gates (Strictly Following Spec 06 §4–§5)

All conformance gates align to **Spec 06's authoritative Phase 0–7 roadmap**. The suites that exercise `CRL` today (`conformance/`, Node only):

* `transition-parity.test.ts`: every vector and 1,000 generated transitions through Lean, the kernel with the reference and the WASM evaluator, and the Node reducer, and fourteen scenarios through the bundled reducer in QuickJS on a page log. Lean and the kernel agree on code, stage, statement fuel, effects and tables root; the Node reducer on code, stage and root; the page log on code, stage and every table entry apart from Chronolog's own fact and effect ids. A vector exists for every refusal code in the kernel's source. Every genesis the vectors use starts from the root Lean's `genesisState` gives, and 22 bad ones are refused with Lean's code.
* `golden-vectors.test.ts`: the 11 vectors of Spec 06 §5, with canonical bytes, transaction ids, object ids, the escrow program and the statement digest compared with Lean.
* `act-capability.test.ts`: an arbiter's `ActCap`: scope, target, bound digest, total, delegation and revocation, through Lean, the kernel and the Node reducer.
* `effect-ids.test.ts`: request keys, Chronolog effect ids and the effects digest of `GV-10`'s release, against Lean, with the values pinned.
* `native-parity.test.ts`: the evaluator built natively answers as the module does, on sound, damaged and made-up requests (`crates/ledger/oracle/src/programs.rs`), and Lean decides them the same, to the last step.
* `wasm-parity.test.ts`: the pinned artifact, the float-free and import-free checks, ABI refusals, `the escrow vectors and exact fuel cutoffs, checked arithmetic, SHA-256 blocks and canonical datum decoding against Lean and TypeScript.
* `kit-parity.test.ts`: the kit's vesting, treasury, office, person, motion, offer and order predicates and those of vaults and handovers, accepted and refused, at their exact fuel and one step below it, against Lean, TypeScript and the pinned artifact (holds are in `wasm-parity`).
* `crl-arena.test.ts`: every checked program fits the arena on the largest context (measured margin), the encoded-program bound, and arena exhaustion as a deterministic refusal charged the whole fuel limit.
* `prolly-parity.test.ts`: the tables tree's roots agree between `chronolog:prolly` in QuickJS and `@chronolog/peer-session` in Node, and its fuel per fact is pinned.


| Phase | Gate & Implementations Compared | Mandatory Verification & Regression Checks |
| :--- | :--- | :--- |
| **Phase 0 — Semantic Foundation** | **2-Way Reference Parity:**<br>1. Lean 4 `CRL.evalProgram` + `CRL.stepCostExpr` (`formal/lean/ChronologLedger/`)<br>2. Pure TS reference (`@chronolog-ledger/crl-ref`) | • Bit-identical Strict Ledger CBOR bytes, `txId`, outcome, statement fuel and rejection codes on all **11 golden vectors** ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).<br>• **Mandatory negative vectors:** **two escrows, one payout → rejected (`GV-11`)**; **locked beneficiary output → rejected (`GV-12`)**, both `predicate:rejected(1008)`; release at `effectiveTimeMs == deadlineMs` → rejected and refund at `deadlineMs - 1` without the seller → rejected (`GV-13`).<br>• Not yet covered: a boundary corpus for `U64`/`U256` overflow, `MulDivFloor` near `2^256 - 1`, and the static caps of §2.2 beyond what `wasm-parity` and `crl-arena` test. |
| **Phase 1 — Resource Prototype** | Lean 4 proofs (`FM-1`–`FM-4`) + resource kernel over the domain's final prefix | • the escrow Lean 4 theorems (`wellTypedAndBounded`, `noTypeErrAndCostSound`, `relationalEquivalence`, positive witnesses, `two_escrows_one_payout_rejected`, `locked_beneficiary_output_rejected`, `expired_release_rejected`) proved with zero `sorry`.<br>• Mutation suite: deleting `nowMs < datum.deadlineMs`, ignoring `allocatedTo`, allowing `OwnedByPredicate` payouts, or bypassing Stage 4 Conservation MUST each be killed by both the Lean theorem and runtime tests. |
| **Phase 2 — Mixed Workspace** | Chronolog page-log session + `collab` and `escrow` (both authored-order) | • Late offline edits in `collab` leave `domainStateRoot('escrow')` and the escrow unchanged (`FM-5`).<br>• An effect release survives Chronolog checkpoint restore (`FM-6`).<br>• A host fault is thrown, never turned into a rejection. |
| **Phase 3 — Portable Verification (`CR-6`)** | **3-Way Differential Parity (`FM-7`):**<br>1. Lean 4 reference<br>2. TS reference<br>3. **`crl-interpreter.wasm`** on **Node 24**, **Chromium**, and **Cloudflare `workerd`**<br>+ **Extended `nanoda-lean4.wasm`** | • Bit-identical outcome across all golden vectors (on Node today) + ≥100,000 `fast-check` well-typed `CRL` programs & contexts (no fuzz suite yet).<br>• Strict `forbidFloats: true` validation rejects deliberate float-opcode / unreachable-float / float-conversion WASM mutants (`WasmModuleRejectedError('float_forbidden')`), omits float scratch locals, includes profile in cache key, and pins `WasmArtifactManifest` for `workerd`.<br>• Identical statement fuel and `vm:fuel_exhausted` cutoffs across Node, Chromium, and `workerd`.<br>• Extended `nanoda-lean4.wasm` accepts genuine `chronolog-proof-cert/v2` for the escrow in Mode 1 (`direct-nanoda`) and **deterministically rejects**: (a) `theorem release_safe : True := trivial` (wrong proposition!), (b) spoofed `CRL.evalProgram` with copied `semanticsHash` string, (c) mutated `programRef` AST, (d) forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) or spoofed standard axiom types. |
| **Phase 4 — Settlement & Demo** | Fixed-committee (`n = 4, 7, 13`, `[4, 1, 1, 1]`) ML-DSA-65 settlement + Carol offline verification | • End-to-end Minimal Core Escrow Demo + `FM-8` fork non-redemption; Carol verifies offline via Option A (replay) or Option B (execution QC) across Node, Chromium, and `workerd`. |
| **Phase 5 — Proof Experiments (`CR-8`)** | A proof verifier in Chronolog's registry, over bounded `CRL` transitions | • Measured prover/verifier latency & memory + independently reviewed QROM + BHT concrete security argument before authorizing value movement. |
