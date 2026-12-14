# 04 — Executable Transition Semantics (`CRL`)

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md); no wire tags or opcode numbers are frozen prior to Phase 0 Lean 4 + TypeScript golden conformance vectors)  
**Central Question:** *What is the smallest structurally total, formally verifiable machine capable of expressing economic transition predicates portably across Lean 4, TypeScript, and a single statically bundled WASM interpreter?*  
**Sole Canonical Owner Of (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** `CRL` AST (`Ty` including `OutcomeTy`, complete `Expr`), typing rules, aggregate type-expansion and scratch bounds, structurally total Lean 4 `evalExpr` / `evalProgram`, exact cumulative cost semantics (`stepCostExpr`, `staticMaxSteps`, `staticMaxScratchBytes`), `crl-interpreter.wasm` ABI and float-free instrumentation profile, extended `nanoda-lean4.wasm` proposition/AST verifier, `chronolog-proof-cert/v2`, and `escrow_v1`.  
**Imports Normatively From:**
* [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md) — Normative Hash Preimage Registry (§2.2), Strict Ledger CBOR Profile (§2.3), `CR-6` / `CR-8`.
* [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) — `U256`, `OwnershipGuard`, `VersionedObject`, `ProposedIdentity`, `ProposedObject`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, `OutboxRecord`, Universal Conservation Checker, and the authoritative 6-stage execution pipeline (§2.2).
* [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md) — Authoritative Phase 0–7 roadmap (§4) and the 18 Phase 0 golden conformance vectors (§5).  
**Upstream References:** [`docs/VERIFICATION.md`](file:///home/werg/chronolog/docs/VERIFICATION.md), [`specs/lean/LedgerProofV1.lean`](file:///home/werg/chronolog/specs/lean/LedgerProofV1.lean), [`specs/lean/wasi-checker/src/main.rs`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs), [`packages/records/src/verification-objects.ts`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts), [`packages/verify/src/lean.ts`](file:///home/werg/chronolog/packages/verify/src/lean.ts), [`packages/kernel/src/fuel.ts`](file:///home/werg/chronolog/packages/kernel/src/fuel.ts), [`packages/materializer/src/wasm-instrumentation.ts`](file:///home/werg/chronolog/packages/materializer/src/wasm-instrumentation.ts), [`packages/peer-session/src/workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts)

> **Working-Draft & Roadmap Alignment Policy (`§5`):** Per [Spec 00 §2](00-CHRONOLOG-REFACTORS.md) and [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md), **Phase 0** requires only the executable Lean 4 reference evaluator (`formal/lean/ChronologLedger/`), the independent TypeScript reference evaluator (`@chronolog/crl-ref`), Strict Ledger CBOR codecs, and bit-identical agreement across all **18 Phase 0 golden conformance vectors**. No wire tag or opcode numbering freezes before those 18 vectors pass. The float-free `crl-interpreter.wasm` build, strict `forbidFloats` instrumentation, static `workerd` build-manifest pinning, and extended `nanoda-lean4.wasm` proposition/AST checker land in **Phase 3 (`PR-B` / `CR-6`)**.

---

## 1. Design Philosophy — One Directly Interpreted Small Formal Core (`CRL`)

Earlier exploratory drafts proposed a dual-toolchain stack (Lean-to-WASM and Lean-to-RISC-V compilers, a `no_std` Rust contract SDK with a custom linearity checker, a Rust-to-Lean extraction pipeline, and dynamic WASM contract loading). That design compounds compiler-correspondence obligations, breaks Cloudflare Workers portability, and enlarges the trusted computing base (TCB) by orders of magnitude.

`chronolog-ledger` instead adopts **one tiny, directly executable, structurally total contract language — `CRL` (Chronolog Resource Language)** — specified as a complete inductive AST and structurally total evaluator in **Lean 4**, stored as canonical data in Chronolog CAS (`chronolog-crl-ast/v1`), verified in Phase 0–2 against independent Lean 4 + TypeScript evaluators, and executed in Phase 3+ by **one fixed, float-free, statically bundled WASM interpreter (`crl-interpreter.wasm`)**.

```text
                       Lean 4 (`ChronologLedger.CrlEval`)
              ┌────────────────────────┴────────────────────────┐
              │                                                 │
   Machine-checked contract proofs                   Canonical `CRL` AST data
   (checked by extended `nanoda-lean4.wasm`          (`chronolog-crl-ast/v1` in CAS;
    via `chronolog-proof-cert/v2`, Phase 3)           evaluated by Lean & TS in Phase 0)
              │                                                 │
              └────────────────────────┬────────────────────────┘
                                       ▼
                     One fixed `crl-interpreter.wasm`
                (float-free `no_std` Rust, statically bundled
                 via build manifest in Phase 3 / CR-6)
                                       │
                                       ▼
          Authoritative 6-Stage Pipeline & Universal Conservation
                       Checker (Spec 03 §2.2–§2.3)
                                       │
                                       ▼
              Authenticated `LedgerTopicState` (`@chronolog/prolly`)
```

### 1.1 Three Hard Problems Solved at Once

1. **Tiny TCB & Zero Per-Contract Compiler Gap:**  
   Because a `CRL` contract is *canonical AST data* rather than compiled machine code, Lean 4 theorems reason directly over `CRL.evalProgram program ctx` — the exact AST executed at runtime. There is no per-contract JS-to-Lean, Rust-to-Lean, or Lean-to-WASM compiler in the TCB; interpreter correspondence need only be established once for `crl-interpreter.wasm ⇔ CRL.evalProgram`.
2. **True Node / Browser / Cloudflare `workerd` Portability (`CR-6`):**  
   Standard Cloudflare Workers prohibit dynamic `WebAssembly.Module` compilation from arbitrary bytes fetched from CAS ([`workerd-plugin.ts`](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts#L42-L68)). By statically bundling **`crl-interpreter.wasm`** once in Chronolog's bundled interpreter registry — pinned via an explicit build manifest (§3.3) — replicas on Node.js, browsers, and `workerd` execute newly deployed `CRL` contracts from CAS with **zero dynamic WASM compilation**.
3. **Clean Future Path to Transparent Post-Quantum Proving (Phase 5):**  
   Proving one small, float-free, directly interpreted `CRL` transition evaluator behind `CR-8`'s `ProofBackend` interface avoids cross-ISA compiler equivalence between WASM and RISC-V while keeping a single canonical transition relation across execution, stateless verification, and future validity proofs.

### 1.2 Explicit Separation of Correctness Claims & TCB

Each assurance claim in `CRL` has an explicit mechanism, phase, and honest boundary:

| Property | Established By | Phase | Scope / Honest Boundary |
| :--- | :--- | :--- | :--- |
| **Termination** | Structural recursion of Lean 4 `evalExpr` on `Expr` + finite `Vec` fold length (zero ad-hoc fuel parameter) | Phase 0 | Unconditional for all well-typed `CRL` programs. |
| **Abstract Step & Scratch Bounds** | Separate exact cumulative cost semantics `stepCostExpr` + proven static upper bounds `staticMaxSteps` / `staticMaxScratchBytes` | Phase 0 | Machine-checked in Lean 4; independent of WASM instruction counts. |
| **Operational Resource Metering** | `SovereignFuelMeter` (`UsageVector`, shared across each `VerifiedSettlementBatch` per Spec 02 / `CR-4`) | Phase 3 | Enforces actual WASM ops, CBOR decode/encode bytes, and host `sha256` ceilings. |
| **Determinism** | Pure first-order semantics, zero floats, Strict Ledger CBOR (Spec 00 §2.3), frozen materialized inputs | Phase 0 / 3 | Bit-identical `Outcome` across Lean 4, TS ref, and `crl-interpreter.wasm` on Node, Chromium, and `workerd`. |
| **Linearity, Conservation & Payout Allocation** | Independent Stage 4 Universal Conservation Checker + Stage 5d Payout Allocation (Spec 03 §2.2–§2.4) | Phase 0–1 | Enforced outside `CRL`; even a trivially-`accept` predicate cannot mint, destroy, or double-satisfy resources. |
| **Authorization & Functional Correctness** | Contract-specific Lean 4 theorems checked against **policy-supplied propositions** by extended `nanoda-lean4.wasm` | Phase 1 / 3 | Proved over `CRL.evalProgram` with pinned `CRL` semantics and canonical AST extraction (§4). |
| **Interpreter Correspondence (`FM-7`)** | 3-way differential testing (Lean 4 vs TS ref vs `crl-interpreter.wasm`), formal audit, and future Low\*/Aeneas verification | Phase 3 | Not machine-proved at Phase 0; minimized by keeping `crl-interpreter` ~1,200 LOC of float-free `no_std` Rust. |
| **Protocol & Settlement Correctness** | `DomainFoldEngine`, `DomainSettlementTracker`, TLA+ models, and `ClaimBundle`/`VerifiedClaim` (`CR-4`, `CR-5`) | Phase 2–4 | Separate from single-transition predicate validity. |

---

## 2. Exact Grammar, Type System, Aggregate Caps & Context ABI (`P0.8`, `P0.15`)

A `CRL` program is a **stateless, pure validation predicate** invoked by Stage 5c of Spec 03's authoritative 6-stage pipeline ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md#22-state-derived-required-predicates--authoritative-6-stage-execution-pipeline-p07-44)). Every invocation inspects the immutable post-hash materialized `TransitionContext` and returns a terminal `Outcome` (`accept` or `reject(code)`).

### 2.1 Type System (`Ty`) & Alignment with Spec 03 (`P0.8`, `P0.2`)

Every `CRL` expression has a statically checked type from the closed inductive `Ty`, which explicitly includes `OutcomeTy` (`Ty.outcome`) for terminal predicate bodies and aligns all fungible quantities with **Spec 03's canonical `U256`**:

| Type (`Ty`) | Value Type? | Canonical Strict Ledger CBOR Encoding (Spec 00 §2.3) | Usage & Bounds |
| :--- | :---: | :--- | :--- |
| `Bool` | Yes | CBOR simple `false`/`true` (1 B) | Logical truth value. |
| `U64` | Yes | CBOR unsigned int `0 .. 2^64 - 1` (≤ 9 B; exact `bigint` in TS, `UInt64` in Lean) | `effectiveTimeMs`, `authorityHeight`, object `version`, indices, `VecLen`. |
| `U256` | Yes | **Exact `bstr(32)` unsigned big-endian** (34 B; no leading-zero stripping) | **Sole fungible resource amount type across Specs 03–06 (`P0.8`)**, supply caps, `MulDivFloor`. |
| `Bytes32` | Yes | Exact `bstr(32)` (34 B) | `principalId`, `ObjectId`, `ResourceId`, `logId`, `domainIdHash`, `txId`, `agreementDigest`, `CasRef` digest. |
| `Bytes(maxLen)` | Yes | `bstr` of length `0 .. maxLen` (`1 ≤ maxLen ≤ 4096`) | Bounded datums, capability tags, canonical encoded bytes. |
| `Option(T)` | Yes (if `T` is) | `null` (`None`) or `[1, v]` (`Some(v)`) | Checked arithmetic, safe indexing, optional `arbiter`, `DecodeDatum`. |
| `Record(fields)` | Yes (if all `T_i` are) | Deterministic CBOR map with strictly UTF-8-sorted unique keys (`1 .. 32` fields) | Structural product; field names canonically sorted. |
| `Variant(cases)` | Yes (if all `T_i` are) | 2-element CBOR array `[tagName, payload]` (`1 .. 32` cases, UTF-8-sorted unique tags) | Closed tagged sum; `MatchVariant` statically exhaustive. |
| `Vec(T, maxLen)` | Yes (if `T` is) | Definite-length CBOR array of `0 .. maxLen` elements (`1 ≤ maxLen ≤ 256`) | Statically bounded sequence for total `Fold`. |
| `OutcomeTy` | **No** | Terminal return type only (not serializable inside values or `Val`) | Result type of `Accept`, `Reject(code)`, and `Program.body`. |

**Explicitly excluded types:** `U128` (removed to eliminate Spec 03/04 mismatch — all fungible amounts are `U256`), `f16`/`f32`/`f64` floats, signed arbitrary-precision `BigInt`, unbounded `String`/`Bytes`/`Vec`, pointers/references, closures/higher-order functions, recursive types, mutable references, and hash maps.

**Phase 0–1 Fail-Closed Projection Rule (`P0.8`):** Consistent with [Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md#explicit-phase-01-vs-deferred-feature-profile-p08), Phase 0–1 accepts **fungible `U256` resources only** (`amount ≥ 1`, `delegationDepth == 0`, no NFTs, no `DelegateCap`). Before constructing `TransitionContext`, Stage 1b/5b deterministically rejects any deferred or unsupported object shape (`resource:nft_deferred`, `capability:delegation_deferred`, `profile:unsupported_feature`). The `CRL` ABI **never** silently drops, truncates, or erases authority-bearing or resource-bearing fields.

**Canonical `CasRef` Conversion (`P0.2`):** Spec 00 §2.3 encodes `CasRef` as `['cas', bstr(32)]` (rendered `cas:sha256-<64-hex>` at JS/JSON boundaries). When projecting a `CasRef` into `CRL`'s `Bytes32` (such as `OwnershipView.predicateRef`), the host passes its exact 32-byte CAS node digest (`C/packages/records/src/cas.ts` framed CAS node hash, never a raw unframed blob hash).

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
| `MAX_DATUM_BYTES` | `4,096` (4 KiB) | Stage 1d & `DecodeDatum` | Bounds per-object Strict Ledger CBOR datum without silent truncation. |
| `MAX_ENCODED_CONTEXT_BYTES` | `65,536` (64 KiB) | Stage 1d / Stage 5b (`bounds:exceeded`) | Hard cap on serialized `TransitionContext` entering `crl-interpreter.wasm`. |
| `MAX_SCRATCH_BYTES` | `1,048,576` (1 MiB) | `checkProgram` (`staticMaxScratchBytes`) | Guarantees arena allocation stays well inside 4 MiB WASM linear memory. |
| `MAX_ENCODED_PROGRAM_BYTES` | `32,768` (32 KiB) | `checkProgram` (TS), `check_program` (WASM), the Lean parity oracle's wire reader | Untaken branches cost no scratch but still occupy the arena as request bytes and decoded tree. Without this bound, a checked 2.7 MB program with 320 untaken literal branches was accepted by Lean and TypeScript and exhausted the WASM arena. |
| Arena exhaustion | refusal `resource:arena_exhausted`, charged the whole fuel limit | `CrlWasmInterpreter` (`arena_status` export) | The allocator is a pure function of the request bytes, so exhaustion is deterministic under the pinned module and is never a `HostFaultError`. In the kernel it is a `fuelExhausted` refusal. Measured worst case for checked programs on a 64 KiB context: 44.5 % of the 2.75 MiB arena (`conformance/crl-arena.test.ts`); this is measured, not proved. |
| `MAX_AST_NODES` | `4,096` | `checkProgram` | Bounds AST size and `nanoda-lean4.wasm` export size. |
| `MAX_AST_DEPTH` | `64` | `checkProgram` | Guarantees bounded stack depth in `crl-interpreter.wasm`. |
| `MAX_FOLD_NESTING` | `3` | `checkProgram` | Prevents super-polynomial abstract step blowup. |
| `MAX_TX_INPUTS` / `MAX_TX_REFS` / `MAX_TX_OUTPUTS` | `32` / `32` / `32` | Stage 1d & `TransitionContext` | Bounds transaction vectors. |
| `MAX_TX_DELTAS` / `MAX_TX_SIGNERS` / `MAX_TX_EXPORTS` | `16` / `16` / `8` | Stage 1d & `TransitionContext` | Bounds resource deltas, ML-DSA-65 signers, and admitted exports. |

*(Built-in top-level context collections such as `CtxInputs : Vec(ObjectView, 32)` are bounded element-wise by `maxSerializedSize(ObjectView) ≈ 6,155 B ≤ 16,384 B` and collectively by `MAX_ENCODED_CONTEXT_BYTES = 65,536 B`; calling `EncodeCanonical(CtxInputs)` is statically rejected because `maxSerializedSize(Vec(ObjectView, 32)) > 4,096 B`.)*

### 2.3 Complete Expression Grammar (`Expr`) & Typing Rules (`P0.15`)

Every constructor below appears verbatim in the Lean 4 `inductive Expr` (§3.1) — there are zero omitted productions or prose-only extensions:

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
  | CtxTarget                                         -- -> TargetView (Input | OutputInit | ResourceDelta)
  | CtxRedeemer                                       -- -> program.redeemerTy (from TransitionContext.redeemerVal)
  | CtxInputs                                         -- -> Vec(ObjectView, 32)
  | CtxRefInputs                                      -- -> Vec(ObjectView, 32)
  | CtxOutputs                                        -- -> Vec(OutputView, 32)
  | CtxResourceDeltas                                 -- -> Vec(ResourceDeltaView, 16)
  | CtxSigners                                        -- -> Vec(Bytes32, 16)
  | CtxHasCap(principalE : Expr, capTagE : Expr)      -- Bytes32 × Bytes(64) -> Bool (at authorityCut)
  | CtxEffectiveTimeMs                                -- -> U64 (committed batch effectiveTimeMs!)
  | CtxAuthorityHeight                                -- -> U64
  | CtxLogId                                          -- -> Bytes32
  | CtxDomainIdHash                                   -- -> Bytes32
  | CtxTxId                                           -- -> Bytes32
  | CtxCertifiedExports                               -- -> Vec(ExportView, 8)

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
  amount     : U256,        -- exact U256 fungible quantity (Spec 03 §1.2; strictly > 0)
  resourceId : Bytes32,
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
  Input         : U64,      -- consumedInputs[idx] (consume mode)
  OutputInit    : U64,      -- proposedOutputs[idx] (init mode)
  ResourceDelta : U64,      -- resourceDeltas[idx] (mint/burn policy mode)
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
  amount                 : U256,
  authorizingCapObjectId : Bytes32,
  direction              : Variant { Burn : UnitTy, Mint : UnitTy },
  resourceId             : Bytes32,
}

type ExportView = Record {
  certifiedHeight    : U64,
  claimTypeHash      : Bytes32,
  exportId           : Bytes32,
  payloadDigest      : Bytes32,
  sourceDomainIdHash : Bytes32,
  sourceLogId        : Bytes32,
}
```

#### Exact Invocation Entry, `CtxTarget`, `CtxRedeemer` & `OutputInit` Semantics

Each `CRL` `Program` declares `(version, datumTy, redeemerTy, body)` where `body` type-checks to `OutcomeTy` in initial environment `[redeemerTy, datumTy]` (`Var(0) = redeemer`, `Var(1) = targetDatum`; `CtxRedeemer` also evaluates directly to `ctx.redeemerVal : redeemerTy`).

Before evaluating `prog.body`, the interpreter resolves `ctx.target` deterministically:

1. **`TargetView.Input(inIdx)` (Consume Mode):**
   * Requires `inIdx < ctx.inputs.length` (guaranteed by Stage 5a).
   * Decodes `ctx.inputs[inIdx].datumBytes` as `prog.datumTy` (Strict Ledger CBOR). On mismatch, returns deterministic `Outcome.reject(ERR_BAD_DATUM)`.
   * Decodes the matched `redeemersByTarget` entry for `{ kind: 'input', index: inIdx }` as `prog.redeemerTy`. On mismatch, returns `Outcome.reject(ERR_BAD_REDEEMER)`.
2. **`TargetView.OutputInit(outIdx)` (Output-Initialization Mode):**
   * Invoked automatically by Stage 5a whenever `proposedOutputs[outIdx].ownership` is `SharedByPredicate` OR `OwnedByPredicate` with `checkOnInit === true` (Spec 03 §2.2).
   * Requires `outIdx < ctx.outputs.length`.
   * There is **no** consumed `selfObject`; instead, the interpreter decodes **`ctx.outputs[outIdx].datumBytes`** as `prog.datumTy` (returning `ERR_BAD_DATUM` on mismatch) and decodes the matched `redeemersByTarget` entry for `{ kind: 'output', index: outIdx }` as `prog.redeemerTy` (returning `ERR_BAD_REDEEMER` on mismatch).
   * The predicate inspects `CtxTarget` (`OutputInit(outIdx)`) and `VecGet(CtxOutputs, outIdx)` to verify the newly created object's ownership guard, exact locked resources, `hasCapability`, and creation authorization/provenance (e.g., `escrow_v1`'s `Init` branch in §6.2).
3. **`TargetView.ResourceDelta(deltaIdx)` (Issuance / Burn Policy Mode):**
   * Invoked automatically by Stage 5a when `ResourceDescriptor.policyPredicateRef !== null`.
   * Decodes the resource descriptor's canonical policy datum (or `UnitTy` if unused) as `prog.datumTy`, and decodes the matched `{ kind: 'resourceDelta', index: deltaIdx }` redeemer as `prog.redeemerTy`.

### 2.5 Explicitly Excluded from `CRL` v1

To keep the formal core small, parallelizable, and immune to reentrancy:
1. **No synchronous mutable subcalls** — multi-party workflows compose at the `TransitionIntent` level, where every state-derived predicate inspects the exact same frozen post-hash `TransitionContext`.
2. **No mutable callbacks or read-only reentrancy** — predicates never observe partially mutated state.
3. **No dynamic code loading or higher-order closures** — every predicate is a closed `CRL` AST pinned by `programRef` in CAS.
4. **No ambient state reads** — predicates read only `TransitionContext` (`inputs`, `refInputs`, `outputs`, `resourceDeltas`, `certifiedExports`, and pre-materialized `authorityCut` capabilities).
5. **No unbounded recursion or `while` loops** — every iteration is a `Fold` over a finite `Vec(T, maxLen)`.

---

## 3. Structurally Total Lean 4 Semantics, Exact Cumulative Cost & Fixed Interpreter

### 3.1 Three Strictly Separated Semantic & Resource Layers (`P0.15`)

To eliminate the non-cumulative recursion-depth bug in earlier drafts, `CRL` strictly separates **pure mathematical semantics**, **exact cumulative abstract cost**, and **operational WASM metering**:

1. **Layer A — Structurally Total Mathematical Evaluator (`evalExpr` / `evalProgram` in `formal/lean/ChronologLedger/CrlEval.lean`):**
   * **Zero ad-hoc `fuel` parameter inside `evalExpr`!**
   * `evalExpr` is proven terminating in Lean 4 directly by well-founded structural recursion on `Expr` (and finite list traversal inside `Fold`). There is no `.outOfSteps` constructor in `EvalResult`.
2. **Layer B — Exact Cumulative Cost Semantics (`stepCostExpr`, `staticMaxSteps`, `staticMaxScratchBytes` in `formal/lean/ChronologLedger/CrlCost.lean`):**
   * `stepCostExpr : TransitionContext → List Val → Expr → Nat` sums **every evaluated subexpression and every executed `Fold` iteration cumulatively** (threading exact intermediate accumulator values so branch-dependent costs are accounted accurately).
   * `staticMaxSteps : List Ty → Expr → Nat` and `staticMaxScratchBytes : List Ty → Expr → Nat` define complete structural upper bounds over **every** `Expr` constructor.
   * `CrlMeta.lean` proves **`step_cost_le_static_max`**: for every well-typed program and well-typed context, `stepCostExpr ctx env body ≤ staticMaxSteps Γ body` and `scratchBytes ≤ staticMaxScratchBytes Γ body ≤ MAX_SCRATCH_BYTES`.
   * A domain's binding policy rejects any `CRL` program whose `staticMaxSteps` or `staticMaxScratchBytes` exceeds the domain ceiling.
3. **Layer C — Operational WASM Metering (`SovereignFuelMeter` / `UsageVector` in Phase 3):**
   * `staticMaxSteps` bounds the *abstract `CRL` step model*; it does **not** claim to prove exact WASM instruction counts, CBOR decoding CPU cycles, or host SHA-256 cycles.
   * Runtime enforcement inside `DomainFoldEngine` remains strictly under Chronolog's deterministic `SovereignFuelMeter` ([`packages/kernel/src/fuel.ts`](file:///home/werg/chronolog/packages/kernel/src/fuel.ts)), accounting `UsageVector` across the **entire `VerifiedSettlementBatch`** (`perStatementMaxFuel`, Spec 02 / `CR-4`).

### 3.2 Complete Lean 4 AST, Total Evaluator & Cumulative Cost Model (`formal/lean/ChronologLedger/`)

```lean
namespace ChronologLedger.CRL

inductive Ty where
  | bool
  | u64
  | u256
  | bytes32
  | bytes (maxLen : Nat)
  | option (inner : Ty)
  | record (fields : List (String × Ty))
  | variant (cases : List (String × Ty))
  | vec (elem : Ty) (maxLen : Nat)
  | outcome
  deriving Repr, DecidableEq

inductive Val where
  | vBool (b : Bool)
  | vU64 (n : UInt64)
  | vU256 (n : Nat)                   -- invariant: n < 2^256
  | vBytes32 (b : ByteArray)          -- invariant: b.size = 32
  | vBytes (b : ByteArray)
  | vNone
  | vSome (v : Val)
  | vRecord (fields : List Val)
  | vVariant (tagIdx : Nat) (payload : Val)
  | vVec (elems : List Val)
  deriving Repr, DecidableEq

inductive Outcome where
  | accept
  | reject (code : UInt32)
  deriving Repr, DecidableEq

inductive EvalResult where
  | ok (v : Val)
  | done (o : Outcome)
  | typeErr                           -- proved unreachable by `type_safety_no_typeErr`
  deriving Repr, DecidableEq

inductive Target where
  | input (idx : UInt64)
  | outputInit (idx : UInt64)
  | resourceDelta (idx : UInt64)
  deriving Repr, DecidableEq

/-- Complete CRL Expression AST (every production explicitly enumerated). -/
inductive Expr where
  -- Literals & Bindings
  | litBool         (b : Bool)
  | litU64          (n : UInt64)
  | litU256         (n : Nat)
  | litBytes32      (b : ByteArray)
  | litBytes        (b : ByteArray) (maxLen : Nat)
  | var             (idx : Nat)
  | letBind         (e1 : Expr) (body : Expr)
  -- Control Flow
  | ite             (cond : Expr) (thenE : Expr) (elseE : Expr)
  | matchOption     (scrutinee : Expr) (noneE : Expr) (someBody : Expr)
  | matchVariant    (scrutinee : Expr) (branches : List Expr)
  -- Constructors & Projections
  | noneOf          (innerTy : Ty)
  | someOf          (e : Expr)
  | mkRecord        (ty : Ty) (fields : List Expr)
  | getField        (recE : Expr) (fieldIdx : Nat)
  | mkVariant       (variantTy : Ty) (tagIdx : Nat) (payloadE : Expr)
  | emptyVec        (elemTy : Ty) (maxLen : Nat)
  | vecLen          (vecE : Expr)
  | vecGet          (vecE : Expr) (idxE : Expr)
  -- Bounded Iteration
  | fold            (vecE : Expr) (initE : Expr) (stepBody : Expr)
  -- Equality, Ordering & Logic
  | eq              (a : Expr) (b : Expr)
  | lt              (a : Expr) (b : Expr)
  | le              (a : Expr) (b : Expr)
  | not             (a : Expr)
  | and             (a : Expr) (b : Expr)
  | or              (a : Expr) (b : Expr)
  -- Checked Arithmetic
  | addChecked      (a : Expr) (b : Expr)
  | subChecked      (a : Expr) (b : Expr)
  | mulChecked      (a : Expr) (b : Expr)
  | divFloor        (a : Expr) (b : Expr)
  | mulDivFloor     (a : Expr) (b : Expr) (denom : Expr)
  | widenU64ToU256  (e : Expr)
  -- Cryptography, Canonical Encoding & Bounded Decoding
  | sha256          (bytesE : Expr)
  | encodeCanonical (e : Expr)
  | decodeDatum     (targetTy : Ty) (bytesE : Expr)
  -- Read-Only TransitionContext Inspection
  | ctxTarget
  | ctxRedeemer
  | ctxInputs
  | ctxRefInputs
  | ctxOutputs
  | ctxResourceDeltas
  | ctxSigners
  | ctxHasCap       (principalE : Expr) (capTagE : Expr)
  | ctxEffectiveTimeMs
  | ctxAuthorityHeight
  | ctxLogId
  | ctxDomainIdHash
  | ctxTxId
  | ctxCertifiedExports
  -- Terminal Outcome
  | accept
  | reject          (code : UInt32)
  deriving Repr, DecidableEq

structure TransitionContext where
  target           : Target
  redeemerVal      : Val                        -- decoded `redeemerTy` for `target`
  targetDatumVal   : Val                        -- decoded `datumTy` for `target` (input or outputInit)
  logId            : ByteArray                  -- 32 B
  domainIdHash     : ByteArray                  -- 32 B
  txId             : ByteArray                  -- 32 B
  authorityHeight  : UInt64
  effectiveTimeMs  : UInt64                     -- committed batch effectiveTimeMs
  inputs           : List Val                   -- <= MAX_TX_INPUTS (ObjectView)
  refInputs        : List Val                   -- <= MAX_TX_REFS (ObjectView)
  outputs          : List Val                   -- <= MAX_TX_OUTPUTS (OutputView)
  resourceDeltas   : List Val                   -- <= MAX_TX_DELTAS (ResourceDeltaView)
  signers          : List ByteArray             -- <= MAX_TX_SIGNERS (PrincipalIds)
  caps             : List (ByteArray × ByteArray) -- (principalId, capTag) at authorityCut
  certifiedExports : List Val                   -- <= MAX_TX_EXPORTS (ExportView)

structure Program where
  version    : Nat        -- 1
  datumTy    : Ty
  redeemerTy : Ty
  body       : Expr       -- typed to `Ty.outcome` under `[redeemerTy, datumTy]`

/-- Structurally total big-step evaluator: ZERO ad-hoc fuel, ZERO `partial`, ZERO `unsafe`.
    Termination is proved in Lean 4 by the lexicographic measure:
    `evalExpr` -> `(sizeOf e, 0)`, `evalList` -> `(sizeOf es, 0)`,
    `evalFold` -> `(sizeOf stepBody, xs.length + 1)`. Every recursive call strictly decreases it. -/
mutual
  def evalExpr (ctx : TransitionContext) (env : List Val) : Expr → EvalResult
    | .litBool b => .ok (.vBool b)
    | .litU64 n => .ok (.vU64 n)
    | .litU256 n => .ok (.vU256 n)
    | .litBytes32 b => .ok (.vBytes32 b)
    | .litBytes b _ => .ok (.vBytes b)
    | .var idx => match env[idx]? with | some v => .ok v | none => .typeErr
    | .letBind e1 body =>
        match evalExpr ctx env e1 with
        | .ok v1 => evalExpr ctx (v1 :: env) body
        | other  => other
    | .ite cond t e =>
        match evalExpr ctx env cond with
        | .ok (.vBool true)  => evalExpr ctx env t
        | .ok (.vBool false) => evalExpr ctx env e
        | _                  => .typeErr
    | .matchOption scrut noneE someBody =>
        match evalExpr ctx env scrut with
        | .ok .vNone       => evalExpr ctx env noneE
        | .ok (.vSome v)   => evalExpr ctx (v :: env) someBody
        | _                => .typeErr
    | .matchVariant scrut branches =>
        match evalExpr ctx env scrut with
        | .ok (.vVariant idx payload) =>
            match branches[idx]? with
            | some br => evalExpr ctx (payload :: env) br   -- Var(0) = payload
            | none    => .typeErr
        | _ => .typeErr
    | .noneOf _ => .ok .vNone
    | .someOf e =>
        match evalExpr ctx env e with
        | .ok v => .ok (.vSome v)
        | other => other
    | .mkRecord _ fields =>
        match evalList ctx env fields with
        | .ok vs => .ok (.vRecord vs)
        | .error err => err
    | .getField recE idx =>
        match evalExpr ctx env recE with
        | .ok (.vRecord fs) => match fs[idx]? with | some v => .ok v | none => .typeErr
        | _ => .typeErr
    | .mkVariant _ tagIdx payloadE =>
        match evalExpr ctx env payloadE with
        | .ok v => .ok (.vVariant tagIdx v)
        | other => other
    | .emptyVec _ _ => .ok (.vVec [])
    | .vecLen vecE =>
        match evalExpr ctx env vecE with
        | .ok (.vVec xs) => .ok (.vU64 xs.length.toUInt64)
        | _ => .typeErr
    | .vecGet vecE idxE =>
        match evalExpr ctx env vecE, evalExpr ctx env idxE with
        | .ok (.vVec xs), .ok (.vU64 i) =>
            match xs[i.toNat]? with
            | some v => .ok (.vSome v)
            | none   => .ok .vNone
        | _, _ => .typeErr
    | .fold vecE initE stepBody =>
        match evalExpr ctx env vecE, evalExpr ctx env initE with
        | .ok (.vVec xs), .ok initVal =>
            evalFold ctx env stepBody xs initVal
        | _, _ => .typeErr
    | .eq a b =>
        match evalExpr ctx env a, evalExpr ctx env b with
        | .ok va, .ok vb => .ok (.vBool (va == vb))
        | _, _ => .typeErr
    | .lt a b => evalCmpLt (evalExpr ctx env a) (evalExpr ctx env b)
    | .le a b => evalCmpLe (evalExpr ctx env a) (evalExpr ctx env b)
    | .not a =>
        match evalExpr ctx env a with
        | .ok (.vBool b) => .ok (.vBool (!b))
        | _ => .typeErr
    | .and a b =>
        match evalExpr ctx env a with
        | .ok (.vBool false) => .ok (.vBool false)
        | .ok (.vBool true)  => evalExpr ctx env b
        | _ => .typeErr
    | .or a b =>
        match evalExpr ctx env a with
        | .ok (.vBool true)  => .ok (.vBool true)
        | .ok (.vBool false) => evalExpr ctx env b
        | _ => .typeErr
    | .addChecked a b => evalAddChecked (evalExpr ctx env a) (evalExpr ctx env b)
    | .subChecked a b => evalSubChecked (evalExpr ctx env a) (evalExpr ctx env b)
    | .mulChecked a b => evalMulChecked (evalExpr ctx env a) (evalExpr ctx env b)
    | .divFloor a b => evalDivFloor (evalExpr ctx env a) (evalExpr ctx env b)
    | .mulDivFloor a b d => evalMulDivFloor (evalExpr ctx env a) (evalExpr ctx env b) (evalExpr ctx env d)
    | .widenU64ToU256 e =>
        match evalExpr ctx env e with
        | .ok (.vU64 n) => .ok (.vU256 n.toNat)
        | _ => .typeErr
    | .sha256 bytesE =>
        match evalExpr ctx env bytesE with
        | .ok (.vBytes b)   => .ok (.vBytes32 (sha256Pure b))
        | .ok (.vBytes32 b) => .ok (.vBytes32 (sha256Pure b))
        | _ => .typeErr
    | .encodeCanonical e =>
        match evalExpr ctx env e with
        | .ok v => .ok (.vBytes (encodeStrictLedgerCborVal v))
        | other => other
    | .decodeDatum targetTy bytesE =>
        match evalExpr ctx env bytesE with
        | .ok (.vBytes b) =>
            match decodeStrictLedgerCborVal targetTy b with
            | some v => .ok (.vSome v)
            | none   => .ok .vNone
        | _ => .typeErr
    | .ctxTarget => .ok (encodeTargetVal ctx.target)
    | .ctxRedeemer => .ok ctx.redeemerVal
    | .ctxInputs => .ok (.vVec ctx.inputs)
    | .ctxRefInputs => .ok (.vVec ctx.refInputs)
    | .ctxOutputs => .ok (.vVec ctx.outputs)
    | .ctxResourceDeltas => .ok (.vVec ctx.resourceDeltas)
    | .ctxSigners => .ok (.vVec (ctx.signers.map .vBytes32))
    | .ctxHasCap pE tagE =>
        match evalExpr ctx env pE, evalExpr ctx env tagE with
        | .ok (.vBytes32 p), .ok (.vBytes tag) => .ok (.vBool (ctx.caps.contains (p, tag)))
        | _, _ => .typeErr
    | .ctxEffectiveTimeMs => .ok (.vU64 ctx.effectiveTimeMs)
    | .ctxAuthorityHeight => .ok (.vU64 ctx.authorityHeight)
    | .ctxLogId => .ok (.vBytes32 ctx.logId)
    | .ctxDomainIdHash => .ok (.vBytes32 ctx.domainIdHash)
    | .ctxTxId => .ok (.vBytes32 ctx.txId)
    | .ctxCertifiedExports => .ok (.vVec ctx.certifiedExports)
    | .accept => .done .accept
    | .reject code => .done (.reject code)

  def evalList (ctx : TransitionContext) (env : List Val) : List Expr → Except EvalResult (List Val)
    | [] => .ok []
    | e :: es =>
        match evalExpr ctx env e with
        | .ok v => match evalList ctx env es with
                   | .ok vs => .ok (v :: vs)
                   | .error err => .error err
        | other => .error other

  def evalFold (ctx : TransitionContext) (env : List Val) (stepBody : Expr) :
      List Val → Val → EvalResult
    | [], acc => .ok acc
    | x :: xs, acc =>
        match evalExpr ctx (x :: acc :: env) stepBody with
        | .ok nextAcc => evalFold ctx env stepBody xs nextAcc
        | other       => other
end

/-- Top-level total predicate semantics (never returns `.typeErr` for well-typed inputs). -/
def evalProgram (prog : Program) (ctx : TransitionContext) : EvalResult :=
  evalExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] prog.body
```

#### Exact Cumulative Cost Semantics (`CrlCost.lean`)

`stepCostExpr` is defined structurally alongside `evalExpr` and **sums cumulatively** across every subexpression and every executed `Fold` iteration:

```lean
/-- Exact cumulative abstract step cost for executing `e` under `(ctx, env)`.
    Every subexpression and every fold iteration contributes additively. -/
def stepCostExpr (ctx : TransitionContext) (env : List Val) : Expr → Nat
  | .litBool _ | .litU64 _ | .litU256 _ | .litBytes32 _ | .litBytes _ _
  | .var _ | .noneOf _ | .emptyVec _ _ | .accept | .reject _
  | .ctxTarget | .ctxRedeemer | .ctxInputs | .ctxRefInputs | .ctxOutputs
  | .ctxResourceDeltas | .ctxSigners | .ctxEffectiveTimeMs | .ctxAuthorityHeight
  | .ctxLogId | .ctxDomainIdHash | .ctxTxId | .ctxCertifiedExports => 1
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
  | .addChecked a b | .subChecked a b | .mulChecked a b | .divFloor a b =>
      1 + stepCostExpr ctx env a + stepCostExpr ctx env b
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
      4 + stepCostExpr ctx env a + stepCostExpr ctx env b + stepCostExpr ctx env d
  | .sha256 bytesE =>
      let cb := stepCostExpr ctx env bytesE
      let blocks := match evalExpr ctx env bytesE with
        | .ok (.vBytes b)   => (b.size + 63) / 64 + 1
        | .ok (.vBytes32 _) => 1
        | _                 => 0
      1 + cb + blocks * 16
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

The matching static upper bound `staticMaxSteps (Γ : List Ty) (prog : Program) (e : Expr) : Nat` replaces runtime values with their static type upper bounds (`maxLen` for `Fold`, `max` across branches for `Ite`/`MatchOption`/`MatchVariant`, `maxSerializedSize(ty)` for `Eq`/`Sha256`/`EncodeCanonical`/`DecodeDatum`, and `MAX_CAPS_SNAPSHOT` for `CtxHasCap`). `CrlMeta.lean` proves two core metatheorems once for all `CRL` programs:

1. **`type_safety_no_typeErr`:** For any `prog` with `checkProgram prog = .ok bounds` and well-typed `ctx`, `∃ o : Outcome, evalProgram prog ctx = .done o` (in particular, `evalProgram` **never** returns `.typeErr` or `.ok _`).
2. **`step_cost_le_static_max`:** Under the same hypotheses, `stepCostExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] prog.body ≤ bounds.maxSteps` and `scratchUsage ≤ bounds.maxScratchBytes ≤ MAX_SCRATCH_BYTES`.

### 3.3 Canonical CAS Encoding (`chronolog-crl-ast/v1`) & Fixed Interpreter (`crl-interpreter.wasm`, Phase 3)

A `CRL` program is stored as a canonical Strict Ledger CBOR CAS node (`format: 'chronolog-crl-ast/v1'`). Consistent with [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md) and [`packages/records/src/cas.ts`](file:///home/werg/chronolog/packages/records/src/cas.ts#L226-L228), **`programRef` is the canonical Chronolog CAS node hash** (including links and CAS node domain framing — never a raw content SHA-256).

In **Phase 3 (`PR-B` / `CR-6`)**, **`crl-interpreter.wasm`** (~1,200 LOC of `#![no_std]` Rust in `crates/crl-interpreter/`) executes `chronolog-crl-ast/v1` programs across Node.js, browsers, and Cloudflare `workerd`:

* **Reproducible Float-Free Build:** Compiled to `wasm32-unknown-unknown` under a pinned `rust-toolchain.toml` (`-C opt-level=s -C target-feature=-simd128 -C panic=abort`), zero floating-point types or soft-float routines.
* **Strict Float-Free Validation & Instrumentation (`CR-6`, `P0.16`):**
  Upstream [`wasm-instrumentation.ts`](file:///home/werg/chronolog/packages/materializer/src/wasm-instrumentation.ts#L558-L566) currently injects float scratch locals (`f32`/`f64`). Under `forbidFloats: true` (`profile: 'wasm-strict'`), the validator and instrumenter MUST:
  1. Reject any `f32`/`f64` type or instruction across **all** module sections: function/block/table/result **types**, **imports**, **locals**, **globals**, float arithmetic/comparisons/**conversions** (`f32.*`, `f64.*`, `*.trunc_f*`, `f*.convert_*`, `*.reinterpret_f*`, `f*.reinterpret_*`), float memory loads/stores, SIMD float ops, and **unreachable** code blocks (dead-code float instructions MUST still reject with `WasmModuleRejectedError('float_forbidden')`);
  2. Emit **zero** float scratch locals in the instrumented output and re-run strict float-free validation on the post-instrumentation WASM bytes;
  3. Include `{ forbidFloats: true, instrumenterVersion, maxMemoryBytes, maxCallDepth }` in the **instrumentation cache key** so a non-strict cached module can never be served to a strict domain.
* **Static `workerd` Build-Manifest Pinning (`P0.16`):**
  Because Cloudflare Workers (`workerd-plugin.ts:42–68`) imports a precompiled `WebAssembly.Module` handle whose raw bytes cannot be extracted or re-hashed at runtime, both `crl-interpreter.wasm` and `nanoda-lean4.wasm` are authenticated via an explicit signed/pinned **Static WASM Build Manifest** (`WasmArtifactManifest = { artifactId, profile: 'wasm-strict', sha256, toolchainVersion, instrumenterVersion, staticImportId }`):
  * On Node.js and browsers, the loader verifies `SHA-256(rawWasmBytes) === manifest.sha256` before instantiation.
  * On Cloudflare `workerd`, the reproducible CI bundler verifies `SHA-256` at bundle time and binds the exact static ES module import to `manifest.staticImportId`, recording `manifest.sha256` in the deployment attestation.
* **Minimal Pure Host ABI:**
  * **Imports:** ONLY `chronolog.sha256(in_ptr: i32, in_len: i32, out_ptr: i32) -> i32` (charging `bytesHashed` on `SovereignFuelMeter`). **Zero `cas_get`, zero `cas_put`, zero WASI, zero clock/RNG.**
  * **Exports:** `memory` (max 64 pages = 4 MiB), `crl_alloc(len: i32) -> i32`, `crl_eval(prog_ptr, prog_len, ctx_ptr, ctx_len, out_ptr, out_cap) -> i32`, plus metering globals `__chronolog_fuel`, `__chronolog_depth`, and `__chronolog_grow_refused`.
* **Strict Fault vs. Rejection Isolation (`Spec 00` Firm Invariant 4):**
  * Missing CAS/prolly nodes (`programRef`, consumed/ref datums, authority cuts) raise **`FoldInterruptedError`** *before* `crl_eval` is called — never synthesized into an `Outcome.reject`.
  * Refused `memory.grow` below declared max (`__chronolog_grow_refused = 1`) or unexpected WASM host trap raises **`HostFaultError`** (retryable infrastructure fault).
  * `Outcome.accept`, `Outcome.reject(code)`, and `vm:fuel_exhausted` (`__chronolog_fuel < 0`) are pure deterministic outcomes identical on every replica.

### 3.4 Alignment with Spec 03's Authoritative 6-Stage Execution Pipeline (`§4.5`)

Spec 04 does **not** define a separate 5-stage pipeline. `CRL` execution plugs directly into **Stage 5** of **[Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md#22-state-derived-required-predicates--authoritative-6-stage-execution-pipeline-p07-44)**'s single authoritative 6-stage deterministic pipeline (which governs canonical rejection precedence across Lean 4, TypeScript, and `crl-interpreter.wasm`):

1. **Stage 1 (Structural, Profile & Bounds Precheck):** Strict Ledger CBOR, Phase 0–1 fungible-only profile gate (rejects NFTs / `DelegateCap`), height window, output/datum/context-byte (`≤ 65,536 B`) and `perStatementMaxFuel` bounds, sorted/unique inputs & signers, `ProposedIdentity` injectivity, optional `commandId` idempotency.
2. **Stage 2 (Existence, Ordering-Mode & Ownership Class):** Live/unconsumed exclusivity in `@chronolog/prolly`, no `immutable` consumption, successor `u64` overflow check, `'settled-sequence'` mode gate (missing CAS/prolly node ⇒ `FoldInterruptedError`).
3. **Stage 3 (Signatures, Authority Cut, Capabilities & Revocation):** Resolve `requiredSigners` at verified `authorityCut`, verify ML-DSA-65 signatures over `sigPayload`, authorize `ownedByPrincipal`, enforce temporal/revocation/scope and **aggregate per-`capId` `totalUsedInTx`** bounds.
4. **Stage 4 (Universal Conservation Checker — Independent of `CRL`):** Checked `U256` fungible conservation `C(a) + M(a) = O(a) + B(a)`, no zero-dust, capped supply enforcement, capability residual conservation & no fabrication.
5. **Stage 5 (State-Derived Pure `CRL` Validation & Payout Allocation):**
   * **5a:** Deterministically derive `RequiredPredicates(S, tx)` from authenticated state, proposed outputs (`sharedByPredicate` or `checkOnInit`), and `ResourceDescriptor.policyPredicateRef`; enforce exact bijection with `redeemersByTarget`.
   * **5b:** Materialize non-circular `txId`, fresh/successor output `ObjectId`s, and resolved `OutputObjectRef`s into the frozen `TransitionContext` (checking `≤ MAX_ENCODED_CONTEXT_BYTES`).
   * **5c:** Evaluate each required `CRL` predicate in canonical target order (Lean/TS ref in Phases 0–2; `crl-interpreter.wasm` under `fuelLimit` in Phase 3+). Every predicate MUST return `Outcome.accept`.
   * **5d:** Enforce transaction-level unencumbered payout allocation (restricted single-escrow shape in Phase 0–1; injective/aggregated obligation check in Phase 2+).
6. **Stage 6 (Atomic Commit, Durable `OutboxRecord` & Rollback):** On full pass, atomically commit `@chronolog/prolly` mutations across `LedgerTopicState` (including kernel-derived durable **`OutboxRecord`**s in `outboxRoot`!) and `DomainHeader` registers; on any Stage 1–5 deterministic rejection, roll back with zero state mutation while charging consumed statement fuel.

---

## 4. Trusted On-Log Proof Verification (`nanoda-lean4.wasm`, `chronolog-proof-cert/v2`, Phase 3 / `CR-6`)

### 4.1 Honest Audit of Current Upstream `wasi-checker` (`P0.16`)

Inspecting upstream [`C/specs/lean/wasi-checker/src/main.rs:270–323`](file:///home/werg/chronolog/specs/lean/wasi-checker/src/main.rs#L270-L323) reveals **three critical gaps** that make the current checker **unsound** for direct `CRL` AST binding without extension:

1. **Theorem-name-only checking:** `main.rs` checks `Some(Declar::Theorem { .. }) => checked.push(req.clone())` — it verifies only that a declaration with the requested name is *some* theorem, **never checking its proposition**! A type-correct `theorem release_safe : True := trivial` passes upstream verification today.
2. **Unauthenticated string literal checks:** `main.rs` compares raw string literals (`semanticsHash`), which an attacker can copy into an export containing a completely different spoofed `CRL.evalProgram` definition (and which also rejects constant references such as `def semanticsHash := CRL.SEMANTICS_EXPORT_SHA256`).
3. **Closed JS-only certificate schema:** [`C/packages/records/src/verification-objects.ts:85–95,268–295`](file:///home/werg/chronolog/packages/records/src/verification-objects.ts#L85-L95) enforces a closed JS Stage-A `chronolog-proof-cert/v1` shape (`srcRef`, `contractHash`, `bodyHash`). Overloading `v1` with incompatible `CRL` fields breaks existing validators.

### 4.2 Extended Trusted Verifier Acceptance Relation (Phase 3 / `PR-B`)

To close `P0.16` cleanly, Phase 3 (`PR-B`) upgrades `specs/lean/wasi-checker/` (`nanoda-lean4.wasm`) so the **trusted verification boundary** establishes all six properties together before accepting a `CRL` proof certificate:

```text
Trusted Acceptance Relation: verifyCrlProofCert(domainPolicy, cert, leanExportBytes, programAstBytes)
  1. Pinned Semantic Environment Check
       • The exact compiled declaration graph & digest of `ChronologLedger.CRL` (`CrlAst`, `CrlEval`,
         `CrlCost`, `CrlMeta`) is compiled into / pinned inside `nanoda-lean4.wasm`.
       • Every referenced declaration in the `ChronologLedger.CRL.*` namespace inside `leanExportBytes`
         MUST match the pinned semantic environment identically (never trusted via a string literal!).
  2. Canonical AST Extraction & CAS Hash Binding (Inside Trusted Checker)
       • Locate `Chronolog.Verified.<contractName>.program` in the checked export environment and
         verify its exact type is `ChronologLedger.CRL.Program`.
       • Quote / extract the closed constructor AST term directly inside the trusted checker into
         canonical `chronolog-crl-ast/v1` Strict Ledger CBOR bytes.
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

Instead of overloading closed `chronolog-proof-cert/v1`, Phase 3 (`PR-B`) defines a clean, versioned **`chronolog-proof-cert/v2`** with an explicit discriminated `target` union:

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
      readonly programRef: CasRef               // canonical chronolog-crl-ast/v1 CAS node hash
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

On the unified `DomainFoldEngine` (`CR-1`, `CR-6`), a domain's binding admission policy separates three orthogonal verification modes (decoupling direct proof verification from legacy `requires_builders_and_seals_sealed`):

| Mode | Policy Name | Who Runs Extended `nanoda-lean4.wasm`? | Trust & Recovery Model | Best Fit |
| :--- | :--- | :--- | :--- | :--- |
| **Mode 1** | `direct-nanoda` | **Every replica deterministically** inside binding activation (statically bundled `nanoda-lean4.wasm` + `SovereignFuelMeter`). | **Zero committee trust, zero challenge window, zero `$builders` dependency.** Missing/invalid cert or mismatched proposition rejects deterministically (`crl:proof_invalid`). | Constitutional `CRL` predicates (`escrow_v1`, transfers, issuance rules). |
| **Mode 2** | `committee-attested` | Pinned verification committee attests `(programRef, certRef, semanticsEnvDigest, obligationProfileId)` via ML-DSA-65 quorum; any replica may re-verify locally. | Committee liveness + independent re-verifiability; avoids heavy Lean exports on constrained edge devices. | Larger multi-module proofs or mobile-first consumer domains. |
| **Mode 3** | `challengeable-derivation` | Optimistic verifier publishes `chronolog-drv/v2`; challengers dispute within bounded window via sealed challenge handler. | Optimistic dispute model (`requires_challenge_handler_sealed` applies *strictly* to Mode 3). | Heavy property suites, TLA+ models, or QuickJS reducers. |

### 4.5 Meaningful Non-Vacuous Proof Obligations (`P0.15`)

Vacuous statements such as `∀ ctx d r, ∃ o, evalProgram prog ctx d r = o` (trivially satisfied by an interpreter that always rejects!) are **explicitly forbidden** as verification obligations. Every `CRL` economic contract profile supplied by domain policy requires five meaningful, non-vacuous theorem classes checked by exact proposition equality:

1. **`wellTypedAndBounded`:** `∃ bounds, CRL.checkProgram program = .ok bounds ∧ bounds.maxSteps ≤ DOMAIN_MAX_STEPS ∧ bounds.maxScratchBytes ≤ DOMAIN_MAX_SCRATCH`.
2. **`noTypeErrAndCostSound`:** For every well-typed `ctx`, `∃ o : Outcome, CRL.evalProgram program ctx = .done o ∧ CRL.stepCostExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] program.body ≤ bounds.maxSteps` (rules out internal semantic guards / `.typeErr` and establishes the cumulative cost bound).
3. **`relationalEquivalence`:** `∀ ctx, CRL.evalProgram program ctx = .done .accept ↔ ContractSpecRelation ctx` — exact **`↔` equivalence** to an independently stated mathematical transition relation (simultaneously proving soundness AND ruling out trivially-rejecting predicates!).
4. **`validTransitionsAccepted`:** Constructive acceptance theorems proving canonical valid instances of every supported transition mode (`Init`, `Release`, `Refund`) return `.done .accept`.
5. **`invalidClassesRejected`:** Explicit rejection theorems proving specific adversarial transition classes return `.done (.reject expectedCode)` — for `escrow_v1`, mandatorily including **two escrows, one payout**, **locked/encumbered beneficiary output**, **post-deadline release**, and **premature unauthorized refund** (§6.3).

---

## 5. Coexistence with QuickJS-NG & Future Rust/Aeneas Path

### 5.1 Two Complementary Execution Tiers Inside One Chronolog Runtime

`CRL` does not replace QuickJS-NG, SQLite-CAS, or `@chronolog/datalog`. Applications assign each domain the minimum agreement and assurance it needs (`CR-2`):

```text
┌────────────────────────────────────────────────┐      ┌──────────────────────────────────────────────────┐
│ Collaborative / Eventual Domain (`collab`)     │      │ Settled Resource Domain (`escrow`)               │
│ • Ordering: `authored-crdt` (offline-first)    │      │ • Ordering: `settled-sequence` (Phases 0–4!)     │
│ • Runtime: QuickJS-NG + SQLite-CAS + Datalog   │      │ • Runtime: `CRL` + Conservation Checker (Spec 03)│
│ • UI: `createLiveView` + per-domain evidence   │      │ • State: `@chronolog/prolly` (`LedgerTopicState`)│
│ • Commitment: `domainStateRoot('collab')`      │      │ • Commitment: `domainStateRoot('escrow')`        │
└───────────────────────┬────────────────────────┘      └────────────────────────┬─────────────────────────┘
                        │                                                        │
   1. Offline edits converge; parties sign                     2. Signed `TransitionIntent` funds escrow bound
      immutable bilateral agreement `agreementDigest` ──────────▶ to `agreementDigest` (closedEnvironment: true)
                                                                                 │
   3. Later edits to `collab` mutate ONLY                      4. Escrow settles under BFT committee; Stage 6
      `domainStateRoot('collab')` — escrow                        writes durable `OutboxRecord` into `outboxRoot`
      datum & `domainStateRoot('escrow')`         ◀────────────── (observed via per-domain `AcceptancePolicy`)
      remain bit-for-bit untouched!
```

* **Zero shared mutable state:** A `CRL` predicate never reads a QuickJS domain's tables directly; it reads immutable bilateral agreement objects (`readOnlyRefs`) or explicitly admitted `CertifiedExport`s inside the signed `TransitionIntent`.
* **Per-domain evidence (`CR-5`):** UI views query `view.evidenceForDomain('collab')` and `view.evidenceForDomain('escrow')` separately — never collapsing mixed-domain evidence into one verdict.
* **Ordered execution in Phases 0–4 (`P0.9`):** Both owned and shared objects in ledger domains execute strictly on `'settled-sequence'` throughout Phases 0–4; `'causal-object'` remains reserved and inactive until its distributed exclusivity/liveness protocol passes Spec 03 §3.1's 8-point qualification gate.

### 5.2 Future Secondary Frontend: `no_std` Rust + `Charon`/`Aeneas` (Post-Phase 4)

Once Phases 0–4 validate `CRL` on real workloads, an optional secondary Rust developer frontend may compile a restricted pure `no_std` Rust DSL (`#[crl_predicate]`) directly to `chronolog-crl-ast/v1` AST bytes (preserving zero dynamic WASM compilation and the exact same `crl-interpreter.wasm` + `nanoda-lean4.wasm` path). Any separate `wasm-strict` compiled-Rust extension remains strictly gated behind an explicit compiler-correspondence admission policy and is never conflated with direct `CRL` AST proofs.

---

## 6. Worked Example: Sound `escrow_v1` Predicate, Lean 4 Theorems & Conformance Suite (`P0.6`)

This worked example implements [Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md#24-canonical-escrow-lifecycle-schema--double-satisfaction-elimination-p06)'s exact three-transition escrow lifecycle, closing both the **two escrows, one payout** double-satisfaction attack and the **locked beneficiary output** attack (`P0.6`).

### 6.1 Canonical Schema (Imported Verbatim from Spec 03 §2.4)

```text
-- Canonical UTF-8 sorted Record matching Spec 03 §2.4 verbatim (U256 amounts!)
type EscrowDatum = Record {
  agreementDigest : Bytes32,        -- SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))
  amount          : U256,           -- Exact U256 locked amount (bstr(32); must be > 0 and equal locked balance)
  arbiter         : Option(Bytes32),
  buyer           : Bytes32,        -- PrincipalId
  deadlineMs      : U64,            -- Compared strictly against committed batch effectiveTimeMs
  resourceId      : Bytes32,        -- Exact ResourceId locked
  seller          : Bytes32,        -- PrincipalId
}

-- Canonical UTF-8 sorted Variant matching Spec 03 §2.4 verbatim (all 3 transitions!)
type EscrowRedeemer = Variant {
  Init    : UnitTy,
  Refund  : UnitTy,
  Release : Record { agreementSignedByBoth : Bool },
}

-- Immutable bilateral agreement object referenced in `CtxRefInputs` during `Init`
-- (Admitted to `objectsRoot` as `Immutable` only after Stage 3 verifies both buyer & seller ML-DSA-65 signatures)
type BilateralAgreementDatum = Record {
  agreementDigest : Bytes32,
  amount          : U256,
  arbiter         : Option(Bytes32),
  buyer           : Bytes32,
  deadlineMs      : U64,
  domainIdHash    : Bytes32,
  logId           : Bytes32,
  resourceId      : Bytes32,
  seller          : Bytes32,
  signedByBuyer   : Bool,
  signedBySeller  : Bool,
}
```

### 6.2 Complete `escrow_v1` Predicate (`Init | Release | Refund`, Phase 0–1 Restricted Profile)

Written in readable `CRL` surface syntax (desugars 1-to-1 to canonical `CRL.Expr` constructors and `chronolog-crl-ast/v1` Strict Ledger CBOR):

```text
-- Canonical predicate rejection codes
const ERR_WRONG_TARGET_MODE            : U32 = 1001u32
const ERR_INVALID_INIT_PARAMS          : U32 = 1002u32
const ERR_AGREEMENT_UNVERIFIED         : U32 = 1003u32
const ERR_INVALID_ESCROW_OUTPUT        : U32 = 1004u32
const ERR_ESCROW_EXPIRED               : U32 = 1005u32
const ERR_RELEASE_UNAUTHORIZED         : U32 = 1006u32
const ERR_REFUND_UNAUTHORIZED_OR_EARLY : U32 = 1007u32
const ERR_RESTRICTED_SHAPE_VIOLATION   : U32 = 1008u32  -- maps to escrow:restricted_shape_violation
const ERR_ENCUMBERED_PAYOUT_REJECTED   : U32 = 1009u32  -- maps to escrow:encumbered_payout_rejected
const ERR_EXACT_PAYOUT_MISMATCH        : U32 = 1010u32

-- Helper 1: true iff `p` is in `ctx.signers()`
fn isSignedBy(signers: Vec(Bytes32, 16), p: Bytes32) -> Bool =
  fold(signers, false, |acc, s| acc || (s == p))

-- Helper 2: true iff `resources` equals exact singleton `[(resourceId, amount)]`
fn hasExactSingleResource(resources: Vec(ResourceEntryView, 16), resId: Bytes32, amt: U256) -> Bool =
  if vecLen(resources) != 1u64 then false
  else match vecGet(resources, 0u64) {
    None    => false,
    Some(r) => (r.resourceId == resId) && (r.amount == amt),
  }

-- Helper 3: true iff `refInputs` contains a verified Immutable BilateralAgreement matching `datum`
fn hasVerifiedAgreementRef(
  refs: Vec(ObjectView, 32), logId: Bytes32, domainIdHash: Bytes32, d: EscrowDatum
) -> Bool =
  fold(refs, false, |found, obj|
    if found then true
    else match obj.ownership {
      Immutable(_) =>
        match decodeDatum(BilateralAgreementDatum, obj.datumBytes) {
          None     => false,
          Some(ag) =>
            (ag.agreementDigest == d.agreementDigest)
            && (ag.logId == logId)
            && (ag.domainIdHash == domainIdHash)
            && (ag.buyer == d.buyer)
            && (ag.seller == d.seller)
            && (ag.arbiter == d.arbiter)
            && (ag.resourceId == d.resourceId)
            && (ag.amount == d.amount)
            && (ag.deadlineMs == d.deadlineMs)
            && ag.signedByBuyer
            && ag.signedBySeller,
        },
      OwnedByPredicate(_)  => false,
      OwnedByPrincipal(_)  => false,
      SharedByPredicate(_) => false,
    })

-- Helper 4: Phase 0-1 Restricted Anti-Double-Satisfaction & Unencumbered Payout Guard (P0.6)
-- Rejects "two escrows, one payout" (1008) AND "locked beneficiary output" (1009)!
fn checkRestrictedPayout(
  inputs: Vec(ObjectView, 32),
  deltas: Vec(ResourceDeltaView, 16),
  outputs: Vec(OutputView, 32),
  beneficiary: Bytes32,
  resId: Bytes32,
  amt: U256
) -> Outcome {
  -- 1. Restricted Phase 0-1 shape: EXACTLY 1 input (this escrow), 0 deltas, EXACTLY 1 output
  if (vecLen(inputs) != 1u64) || (vecLen(deltas) != 0u64) || (vecLen(outputs) != 1u64) then
    reject(ERR_RESTRICTED_SHAPE_VIOLATION)
  else
    match vecGet(outputs, 0u64) {
      None      => reject(ERR_RESTRICTED_SHAPE_VIOLATION),
      Some(out) =>
        -- 2. Output MUST be strictly unencumbered OwnedByPrincipal(beneficiary) with no capability
        match out.ownership {
          OwnedByPrincipal(owner) =>
            if (owner != beneficiary) || out.hasCapability then
              reject(ERR_ENCUMBERED_PAYOUT_REJECTED)
            else if hasExactSingleResource(out.resources, resId, amt) then
              accept
            else
              reject(ERR_EXACT_PAYOUT_MISMATCH),
          Immutable(_)         => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
          OwnedByPredicate(_)  => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
          SharedByPredicate(_) => reject(ERR_ENCUMBERED_PAYOUT_REJECTED),
        }
    }
}

-- Predicate Entrypoint (all helpers inline statically to pure first-order CRL.Expr)
predicate escrow_v1(datum: EscrowDatum, redeemer: EscrowRedeemer) -> Outcome {
  let signers  = ctx.signers();
  let inputs   = ctx.inputs();
  let refIn    = ctx.refInputs();
  let outputs  = ctx.outputs();
  let deltas   = ctx.resourceDeltas();
  let nowMs    = ctx.effectiveTimeMs();
  let target   = ctx.target();

  match redeemer {
    -- =========================================================================
    -- Branch 1: Init (Funding — MUST run in OutputInit(outIdx) mode)
    -- =========================================================================
    Init(_) =>
      match target {
        OutputInit(outIdx) =>
          -- 1a. Strictly positive amount, distinct parties, future deadline, buyer signed
          if (datum.amount == 0u256)
             || (datum.buyer == datum.seller)
             || (datum.deadlineMs <= nowMs)
             || !isSignedBy(signers, datum.buyer) then
            reject(ERR_INVALID_INIT_PARAMS)
          else
            -- 1b. Exact agreementDigest authenticated by BOTH buyer and seller
            --     (via verified Immutable bilateral agreement ref OR direct dual signatures)
            let bilateralOk =
              isSignedBy(signers, datum.seller)
              || hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum);
            if !bilateralOk then
              reject(ERR_AGREEMENT_UNVERIFIED)
            else
              -- 1c. Target output is SharedByPredicate in this domain holding exact (resourceId, amount)
              match vecGet(outputs, outIdx) {
                None      => reject(ERR_INVALID_ESCROW_OUTPUT),
                Some(out) =>
                  match out.ownership {
                    SharedByPredicate(s) =>
                      if (s.domainIdHash == ctx.domainIdHash())
                         && !out.hasCapability
                         && hasExactSingleResource(out.resources, datum.resourceId, datum.amount) then
                        accept
                      else
                        reject(ERR_INVALID_ESCROW_OUTPUT),
                    Immutable(_)        => reject(ERR_INVALID_ESCROW_OUTPUT),
                    OwnedByPredicate(_) => reject(ERR_INVALID_ESCROW_OUTPUT),
                    OwnedByPrincipal(_) => reject(ERR_INVALID_ESCROW_OUTPUT),
                  }
              },
        Input(_)         => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },

    -- =========================================================================
    -- Branch 2: Release (Settlement to Seller — MUST run in Input(inIdx) mode)
    -- =========================================================================
    Release(rel) =>
      match target {
        Input(_) =>
          -- 2a. Strictly before expiry (disjoint from Refund's `nowMs >= deadlineMs`!)
          if !(nowMs < datum.deadlineMs) then
            reject(ERR_ESCROW_EXPIRED)
          else
            -- 2b. Authorized by buyer (mutual if agreementSignedByBoth), OR arbiter with cap + bilateral agreement
            let buyerOk =
              isSignedBy(signers, datum.buyer)
              && (!rel.agreementSignedByBoth || isSignedBy(signers, datum.seller)
                  || hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum));
            let arbiterOk = match datum.arbiter {
              None      => false,
              Some(arb) =>
                rel.agreementSignedByBoth
                && isSignedBy(signers, arb)
                && ctx.hasCap(arb, b"scope:arbiter")
                && hasVerifiedAgreementRef(refIn, ctx.logId(), ctx.domainIdHash(), datum),
            };
            if !(buyerOk || arbiterOk) then
              reject(ERR_RELEASE_UNAUTHORIZED)
            else
              -- 2c. Restricted anti-double-satisfaction + unencumbered payout to seller
              --     (Stage 6 atomically emits kernel-derived durable OutboxRecord 'escrow.released')
              checkRestrictedPayout(inputs, deltas, outputs, datum.seller, datum.resourceId, datum.amount),
        OutputInit(_)    => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },

    -- =========================================================================
    -- Branch 3: Refund (Return to Buyer — MUST run in Input(inIdx) mode)
    -- =========================================================================
    Refund(_) =>
      match target {
        Input(_) =>
          -- 3a. At/after deadline OR voluntary seller cancellation (disjoint from Release!)
          if !((nowMs >= datum.deadlineMs) || isSignedBy(signers, datum.seller)) then
            reject(ERR_REFUND_UNAUTHORIZED_OR_EARLY)
          else
            -- 3b. Restricted anti-double-satisfaction + unencumbered payout to buyer
            --     (Stage 6 atomically emits kernel-derived durable OutboxRecord 'escrow.refunded')
            checkRestrictedPayout(inputs, deltas, outputs, datum.buyer, datum.resourceId, datum.amount),
        OutputInit(_)    => reject(ERR_WRONG_TARGET_MODE),
        ResourceDelta(_) => reject(ERR_WRONG_TARGET_MODE),
      },
  }
}
```

#### Static Cost Note (`P0.15`) & Phase 2+ General Injective Allocation Upgrade

* **No hand-estimated step count (`P0.15`):** Exact static step and scratch bounds for `escrow_v1` are computed mechanically by `CRL.staticMaxSteps escrow_v1` and `CRL.staticMaxScratchBytes escrow_v1` once evaluated by Lean 4 in Phase 0 (all earlier unsupported `< 4,500` step estimates are deleted). Notice `escrow_v1` has **max fold nesting = `1`** (`isSignedBy` over `signers ≤ 16`; `hasVerifiedAgreementRef` over `refInputs ≤ 32`; zero nested output-resource folds!).
* **Durable `OutboxRecord` (`P0.17`):** When `escrow_v1` returns `accept` on `Release` or `Refund`, Stage 6 of Spec 03's pipeline deterministically derives and writes the durable **`OutboxRecord`** (`effectKind: 'escrow.released' | 'escrow.refunded'`, `effectId`, `escrowObjectId`, `agreementDigest`, `beneficiary`, `resourceId`, `amount`, `settledHeight`, `effectiveTimeMs`) into `LedgerTopicState.outboxRoot`.
* **Phase 2+ General Multi-Escrow Composition Upgrade:** When Phase 2+ enables settling multiple escrows (or adding fee/change outputs) in one `TransitionIntent`, `escrow_v2` lifts the `inputs.len == 1 && outputs.len == 1` restriction by pairing with Spec 03 §2.4's Stage 5d kernel-enforced **injective `payoutOutputIndex`** or **aggregated `PayoutObligation` check** over strictly unencumbered `OwnedByPrincipal(beneficiary)` outputs — preserving mathematical immunity to double-satisfaction under arbitrary transaction composition.

### 6.3 Meaningful Machine-Checked Lean 4 Theorem Obligations (`formal/lean/ChronologLedger/EscrowV1.lean`)

Every theorem below is checked by **exact proposition equality** against domain-policy obligations in Phase 3's extended `nanoda-lean4.wasm` (zero vacuous totality theorems, zero string-literal `semanticsHash` spoofing):

```lean
import ChronologLedger.CrlAst
import ChronologLedger.CrlEval
import ChronologLedger.CrlCost
import ChronologLedger.CrlMeta

namespace Chronolog.Verified.escrow_v1

def program : ChronologLedger.CRL.Program :=
  /- exact canonical closed constructor AST of `escrow_v1` above -/

/-- 1. Static well-typedness and mechanical step/scratch bounds. -/
theorem wellTypedAndBounded :
    ∃ bounds,
      CRL.checkProgram program = .ok bounds
      ∧ bounds.maxSteps ≤ DOMAIN_MAX_STEPS
      ∧ bounds.maxScratchBytes ≤ CRL.MAX_SCRATCH_BYTES := by
  ...

/-- 2. Absence of TypeErr / internal guards + cumulative step cost soundness. -/
theorem noTypeErrAndCostSound (ctx : CRL.TransitionContext)
    (hCtx : CRL.WellTypedCtx program ctx) :
    ∃ o : CRL.Outcome,
      CRL.evalProgram program ctx = .done o
      ∧ CRL.stepCostExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] program.body
          ≤ (CRL.staticBounds program).maxSteps := by
  ...

/-- 3. Exact iff equivalence to the separately stated mathematical EscrowSpecRelation
       (rules out both unsound accepts AND trivial always-reject implementations!). -/
theorem relationalEquivalence (ctx : CRL.TransitionContext)
    (d : EscrowDatum) (r : EscrowRedeemer)
    (hCtx : CRL.WellTypedCtx program ctx)
    (hD : ctx.targetDatumVal = encodeEscrowDatum d)
    (hR : ctx.redeemerVal = encodeEscrowRedeemer r) :
    CRL.evalProgram program ctx = .done .accept ↔ EscrowSpecRelation ctx d r := by
  ...

/-- 4. Positive acceptance witnesses: canonical valid Init, Release, and Refund MUST accept. -/
theorem valid_init_accepted : ∃ ctx, EscrowInitValid ctx ∧ CRL.evalProgram program ctx = .done .accept := by ...
theorem valid_release_accepted : ∃ ctx, EscrowReleaseValid ctx ∧ CRL.evalProgram program ctx = .done .accept := by ...
theorem valid_refund_accepted : ∃ ctx, EscrowRefundValid ctx ∧ CRL.evalProgram program ctx = .done .accept := by ...

/-- 5a. Mandatory Negative Safety Theorem (P0.6): TWO ESCROWS, ONE PAYOUT MUST REJECT! -/
theorem two_escrows_one_payout_rejected
    (ctx : CRL.TransitionContext) (d : EscrowDatum) (r : EscrowRedeemer)
    (hConsume : r ≠ .init)
    (hTarget : ∃ i, ctx.target = .input i)
    (hTwoInputs : ctx.inputs.length ≥ 2)
    (hD : ctx.targetDatumVal = encodeEscrowDatum d)
    (hR : ctx.redeemerVal = encodeEscrowRedeemer r) :
    ∃ code, CRL.evalProgram program ctx = .done (.reject code) := by
  ...

/-- 5b. Mandatory Negative Safety Theorem (P0.6): LOCKED / ENCUMBERED BENEFICIARY OUTPUT MUST REJECT! -/
theorem locked_beneficiary_output_rejected
    (ctx : CRL.TransitionContext) (d : EscrowDatum) (r : EscrowRedeemer) (out : OutputView)
    (hConsume : r ≠ .init)
    (hOut : ctx.outputs = [encodeOutputView out])
    (hEncumbered : (∀ p, out.ownership ≠ .ownedByPrincipal p) ∨ out.hasCapability = true)
    (hD : ctx.targetDatumVal = encodeEscrowDatum d)
    (hR : ctx.redeemerVal = encodeEscrowRedeemer r) :
    ∃ code, CRL.evalProgram program ctx = .done (.reject code) := by
  ...

/-- 5c. Deadline Disjointness: Release at or after `deadlineMs` MUST reject. -/
theorem expired_release_rejected
    (ctx : CRL.TransitionContext) (d : EscrowDatum) (signedBoth : Bool)
    (hExpired : ctx.effectiveTimeMs.toNat ≥ d.deadlineMs.toNat)
    (hD : ctx.targetDatumVal = encodeEscrowDatum d)
    (hR : ctx.redeemerVal = encodeEscrowRedeemer (.release signedBoth)) :
    ∃ code, CRL.evalProgram program ctx = .done (.reject code) := by
  ...

/-- 6. Non-interference: mutating unrelated context metadata (`txId`, `authorityHeight`,
       `certifiedExports`) or appending unrelated sibling `refInputs` (leaving all escrow-relevant
       inputs, outputs, signers, time, caps, and matching agreement ref invariant) cannot alter
       `escrow_v1`'s outcome. -/
theorem workspace_edit_noninterference
    (ctx₁ ctx₂ : CRL.TransitionContext)
    (hCore : ctx₁.target = ctx₂.target
           ∧ ctx₁.redeemerVal = ctx₂.redeemerVal
           ∧ ctx₁.targetDatumVal = ctx₂.targetDatumVal
           ∧ ctx₁.logId = ctx₂.logId
           ∧ ctx₁.domainIdHash = ctx₂.domainIdHash
           ∧ ctx₁.effectiveTimeMs = ctx₂.effectiveTimeMs
           ∧ ctx₁.inputs = ctx₂.inputs
           ∧ ctx₁.outputs = ctx₂.outputs
           ∧ ctx₁.resourceDeltas = ctx₂.resourceDeltas
           ∧ ctx₁.signers = ctx₂.signers
           ∧ ctx₁.caps = ctx₂.caps)
    (hAg : hasMatchingAgreementRef ctx₁ = hasMatchingAgreementRef ctx₂) :
    CRL.evalProgram program ctx₁ = CRL.evalProgram program ctx₂ := by
  ...

end Chronolog.Verified.escrow_v1
```

*(Note: Under `CR-2` domain commitment isolation, late offline edits to a sibling collaborative domain do not touch `escrow`'s `TransitionContext` at all — `ctx₁` and `ctx₂` are identical, and even if unrelated non-matching `refInputs` are appended in `Init`, `hasVerifiedAgreementRef` depends only on the matching `Immutable` agreement digest.)*

### 6.4 Phase-Aligned Conformance & Verification Gates (Strictly Following Spec 06 §4–§5)

All conformance gates align strictly to **Spec 06's authoritative Phase 0–7 roadmap** (resolving the earlier Phase 0/1 vs. Phase 3 WASM contradiction):

| Phase | Gate & Implementations Compared | Mandatory Verification & Regression Checks |
| :--- | :--- | :--- |
| **Phase 0 — Semantic Foundation** | **2-Way Reference Parity:**<br>1. Lean 4 `CRL.evalProgram` + `CRL.stepCostExpr` (`formal/lean/ChronologLedger/`)<br>2. Pure TS reference (`@chronolog/crl-ref`) | • 100% bit-identical Strict Ledger CBOR bytes, `txId`, `Outcome`, cumulative `stepCostExpr`, and rejection codes across all **18 Phase 0 golden conformance vectors** ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).<br>• **Mandatory negative vectors:** **two escrows, one payout → rejected (`escrow:restricted_shape_violation`)**; **locked beneficiary output → rejected (`escrow:encumbered_payout_rejected`)**; release at `effectiveTimeMs == deadlineMs` → rejected; refund at `effectiveTimeMs == deadlineMs - 1` without seller → rejected; NFT / `DelegateCap` → deterministic profile rejection.<br>• Mechanical Lean 4 evaluation of `CRL.staticMaxSteps escrow_v1` and `CRL.staticMaxScratchBytes escrow_v1`.<br>• Boundary corpus: `U64`/`U256` overflow/underflow/div-by-zero (`None`), `MulDivFloor` near `2^256 - 1`, `MAX_TYPE_DEPTH = 8`, `MAX_SERIALIZED_TYPE_BYTES = 16,384`, `MAX_ENCODE_CANONICAL_BYTES = 4,096`, `MAX_ENCODED_CONTEXT_BYTES = 65,536`. |
| **Phase 1 — Resource Prototype** | Lean 4 proofs (`FM-1`–`FM-4`) + ordered `'settled-sequence'` resource kernel | • `escrow_v1` Lean 4 theorems (`wellTypedAndBounded`, `noTypeErrAndCostSound`, `relationalEquivalence`, positive witnesses, `two_escrows_one_payout_rejected`, `locked_beneficiary_output_rejected`, `expired_release_rejected`) proved with zero `sorry`.<br>• Mutation suite: deleting `nowMs < datum.deadlineMs`, dropping the `inputs.len == 1` guard, allowing `OwnedByPredicate` payouts, or bypassing Stage 4 Conservation MUST each be killed by both the Lean theorem and runtime tests. |
| **Phase 2 — Mixed Workspace** | `LogApplicationSession` + `collab` (`authored-crdt`) + `escrow` (`settled-sequence`) | • Late offline edits in `collab` leave `domainStateRoot('escrow')` and `escrow_v1` unchanged (`FM-5`).<br>• Stage 6 durable `OutboxRecord` survives `chronolog-checkpoint/v3` restore (`FM-6`).<br>• Missing CAS/prolly nodes yield `FoldInterruptedError` (never `Outcome.reject`). |
| **Phase 3 — Portable Verification (`PR-B` / `CR-6`)** | **3-Way Differential Parity (`FM-7`):**<br>1. Lean 4 reference<br>2. TS reference<br>3. **`crl-interpreter.wasm`** on **Node 24**, **Chromium**, and **Cloudflare `workerd`**<br>+ **Extended `nanoda-lean4.wasm`** | • Bit-identical `Outcome` across all 18 golden vectors + ≥100,000 `fast-check` well-typed `CRL` programs & contexts.<br>• Strict `forbidFloats: true` validation rejects deliberate float-opcode / unreachable-float / float-conversion WASM mutants (`WasmModuleRejectedError('float_forbidden')`), omits float scratch locals, includes profile in cache key, and pins `WasmArtifactManifest` for `workerd`.<br>• Identical `SovereignFuelMeter` `UsageVector` and `vm:fuel_exhausted` cutoffs across Node, Chromium, and `workerd`; `__chronolog_grow_refused = 1` raises `HostFaultError`.<br>• Extended `nanoda-lean4.wasm` accepts genuine `chronolog-proof-cert/v2` for `escrow_v1` in Mode 1 (`direct-nanoda`) and **deterministically rejects**: (a) `theorem release_safe : True := trivial` (wrong proposition!), (b) spoofed `CRL.evalProgram` with copied `semanticsHash` string, (c) mutated `programRef` AST, (d) forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) or spoofed standard axiom types. |
| **Phase 4 — Settlement & Demo** | Fixed-committee (`n = 4, 7, 13`, `[4, 1, 1, 1]`) ML-DSA-65 settlement + Carol offline verification | • End-to-end Minimal Core Escrow Demo + `FM-8` fork non-redemption; Carol verifies offline via Option A (replay) or Option B (execution QC) across Node, Chromium, and `workerd`. |
| **Phase 5 — Proof Experiments (`CR-8`)** | Pluggable `ProofBackend` over bounded `CRL` transitions | • Measured prover/verifier latency & memory + independently reviewed QROM + BHT concrete security argument before authorizing value movement. |
