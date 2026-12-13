# 05 — Post-Quantum Zero-Knowledge Layer (`chronolog:zk`)

**Status:** Draft Specification v0.1 (Implementation-Ready)  
**Repository:** `chronolog-ledger` (downstream of [`chronolog`](file:///home/werg/chronolog/AGENTS.md))  
**Master Contract:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md) · **PQ Baseline:** [POST_QUANTUM_CRYPTOGRAPHY.md](file:///home/werg/chronolog/docs/POST_QUANTUM_CRYPTOGRAPHY.md)  
**Scope:** Strictly post-quantum Plonky3 + WHIR/FRI STARK architecture, canonical CAS proof & verifying-key records (`chronolog-stark-vk/v1`, `chronolog-stark-proof/v1`), Tier-1 deterministic `wasm32-unknown-unknown` verifier (`chronolog:zk`), Lean 4 circuit formal verification (`clean` / `zkLean` → `$seals.specs`), and the three canonical proof systems: ML-DSA-65 quorum aggregation, L2 validity rollups, and private side-log shielded transfers (`chronolog-shielded-note/v1`).

---

## 1. Strictly Post-Quantum Cryptographic Baseline

`chronolog-ledger` enforces an uncompromising, end-to-end post-quantum posture across every consensus, bridge, rollup, and privacy boundary. Every zero-knowledge and succinct proof primitive in this specification is a **transparent, hash-based STARK** requiring **zero trusted setup** and **zero elliptic-curve, pairing, or discrete-logarithm assumptions**.

### 1.1 Hard Ban on Classical Asymmetric & Curve-Based Primitives

The following primitives are **unconditionally forbidden** anywhere in `chronolog:zk`, verifying keys, prover pipelines, proof recursion wrappers, or shielded commitment schemes:

* **Elliptic curves & pairings:** `BN254` (alt_bn128), `BLS12-381`, `BLS12-377`, `BW6-761`, `Pasta` (`Pallas`/`Vesta`), `Curve25519`/`Ed25519`/`Ristretto255`, `secp256k1`, `secp256r1` (`P-256`), `secp384r1`.
* **Discrete-log / pairing polynomial commitment schemes (PCS):** KZG (Kate-Zaverucha-Goldberg), IPA (Inner Product Arguments / Bulletproofs), Hyrax, Dory, Dark/RSA-group accumulators.
* **SNARK wrappers:** Groth16, PLONK-over-EC, Marlin, FFLONK, or Halo2-IPA/KZG final compression wrappers (specifically including RISC-V zkVM "Groth16 compress" modes).
* **Classical algebraic commitments:** Pedersen commitments, ElGamal ciphertexts, Schnorr/ECDSA/EdDSA signatures inside circuits.

**Dual-layer enforcement:**

1. **Runtime protocol gate:** The `chronolog:zk` verifier parses `chronolog-stark-vk/v1` strictly against a closed compile-time whitelist of PQ fields, hash suites, and hash-based PCS protocols (`whir-v1`, `fri-v1`). Any unknown or disallowed identifier immediately fails with `zk:unsupported_vk` before allocating verifier memory.
2. **Build-time supply-chain gate:** Every prover and verifier crate in `chronolog-ledger` enforces a `cargo-deny` ban list forbidding classical EC/pairing crates (`ark-ec`, `ark-bn254`, `ark-bls12-381`, `blst`, `k256`, `p256`, `curve25519-dalek`, `halo2curves`, `sp1-prover/groth16`, `gnark-*`) from entering the dependency graph.

### 1.2 Transparent Hash-Based STARK Architecture (Plonky3 + WHIR, FRI Fallback)

All circuits execute over **Plonky3** Algebraic Intermediate Representations (AIRs) and multilinear/univariate Interactive Oracle Proofs of Proximity (IOPPs) compiled via the Fiat-Shamir (BCS) transform:

* **Primary PCS — WHIR (`whir-v1`):** Wide-Hash-based Interactive Oracle Proofs of Proximity for Constrained Reed-Solomon codes (Arnon–Chiesa–Fenzi–Yogev).
  * In each round $i \in \{0, \dots, R-1\}$, WHIR folds the multilinear evaluation polynomial by a folding factor $2^{k_i}$ (typically $k_i = 4$, reducing degree by $16\times$) while shrinking the evaluation domain by only a smaller factor (typically $2\times$), aggressively lowering the Reed-Solomon code rate $\rho_{i+1} = \rho_i / 2^{k_i - 1}$ or $\rho_i / 2$ across rounds.
  * Because code rate drops rapidly across rounds, later rounds require exponentially fewer Merkle queries to maintain constant soundness, yielding **3–5× smaller proofs and 2–4× faster WASM verification** than classical FRI at identical post-quantum soundness.
  * Each round executes out-of-domain (OOD) sampling, sumcheck folding over the extension field $\mathbb{E}$, shift-query combination, optional Fiat-Shamir proof-of-work grinding (`powBits`), and Merkle opening verification.
* **Fallback PCS — FRI (`fri-v1`):** Standard Plonky3 univariate FRI over two-adic multiplicative cosets.
  * Retained as a first-class, consensus-supported fallback inside `chronolog:zk`. If cryptanalysis ever degrades WHIR's constrained-RS folding assumptions, `$gov` can rotate verifying keys to `fri-v1` with zero ABI change to `chronolog:zk` or `chronolog-wasm/v2`.

### 1.3 Concrete Finite Field & Extension Field Profiles

Base fields are chosen for native 32-bit/64-bit integer arithmetic without floating-point instructions (essential for `wasm32-unknown-unknown` and `ledger-strict` determinism). Extension fields MUST provide sufficient cardinality so that after subtracting interactive Schwartz–Zippel / proximity-gap loss ($\le \log_2(\text{degree} \cdot L) \le 26$ bits for traces up to $2^{22}$ rows), algebraic soundness remains **$\ge 128$ bits**:

| Field Profile ID | Base Prime $p$ | 2-Adicity | Extension $\mathbb{E}$ | $\log_2 |\mathbb{E}|$ | Effective Field Soundness ($N \le 2^{22}$) | Role |
| :--- | :--- | :---: | :--- | :---: | :---: | :--- |
| `babybear-ext5` | $2^{31} - 2^{27} + 1 = 2{,}013{,}265{,}921$ | $27$ | $\mathbb{F}_p[X]/(X^5 - 2)$ | $154.53$ bits | $\ge 128$ bits | **Primary 31-bit outer profile** (Plonky3 / SP1 / OpenVM compatible). |
| `koalabear-ext8` | $2^{31} - 2^{24} + 1 = 2{,}130{,}706{,}433$ | $24$ | $\mathbb{F}_p[X]/(X^8 - 3)$ | $247.91$ bits | $\ge 220$ bits | **High-margin PQ / Provable profile** (fast $x^3$ Poseidon2 S-box, huge QROM field margin). |
| `goldilocks-ext3` | $2^{64} - 2^{32} + 1 = 18{,}446{,}744{,}069{,}414{,}584{,}321$ | $32$ | $\mathbb{F}_p[X]/(X^3 - 2)$ | $192.00$ bits | $\ge 164$ bits | **64-bit conservative profile** (high trace depth up to $2^{28}$, native 64-bit Lean/`clean` limbs). |

> [!IMPORTANT]
> **Why `koalabear-ext4` ($X^4 - 3$) and `babybear-ext4` ($X^4 - 11$) are disallowed for standalone on-log VKs:**  
> Both degree-4 extensions over 31-bit primes have $|\mathbb{E}| \approx 2^{123.6\text{--}123.95}$. Subtracting $\approx 22\text{--}26$ bits for Schwartz–Zippel / proximity-gap list-size error over realistic traces leaves only $\approx 98\text{--}102$ bits of interactive soundness, falling short of the 128-bit target. Degree-4 extensions MAY be used strictly in *internal* recursion sub-layers ONLY when all interactive challenges are independently sampled twice (2-fold parallel soundness amplification) and wrapped into one of the three approved outer field profiles above. `chronolog:zk` rejects any `chronolog-stark-vk/v1` whose `fieldProfile` is not in `{babybear-ext5, koalabear-ext8, goldilocks-ext3}` with `zk:unsupported_vk`.

### 1.4 Hash Commitment Profiles

Merkle vector commitments and Fiat-Shamir sponges support four strictly post-quantum hash profiles. Every profile guarantees a digest width of **at least 256 bits** (explicitly avoiding 8-element 31-bit Poseidon2 digests, which are only $8 \times 30.9 \approx 247$ bits and drop below the 128-bit Grover preimage boundary):

| Hash Profile ID | Construction | Digest Width | S-Box / Rounds | Use Case |
| :--- | :--- | :---: | :--- | :--- |
| `poseidon2-256` | Plonky3 Poseidon2 sponge (width $t=24$, rate $16$, capacity $8$ for 31-bit fields; width $t=12$, rate $8$, capacity $4$ for Goldilocks) | **9 × 31-bit = 278 bits** (BabyBear/KoalaBear)<br>**4 × 64-bit = 256 bits** (Goldilocks) | $x^3$ (KoalaBear), $x^7$ (BabyBear & Goldilocks); full/partial rounds per Grassi–Khovratovich–Schofnegger (2023) + 25% security margin | Fast internal proving & recursive tree aggregation (Circuits 1 & 2 inner layers, Circuit 3 shielded proofs). |
| `poseidon2-384` | Plonky3 Poseidon2 sponge (width $t=24$, rate $12$, capacity $12$ for 31-bit fields; width $t=12$, rate $6$, capacity $6$ for Goldilocks) | **12 × 31-bit = 371 bits** (BabyBear/KoalaBear)<br>**6 × 64-bit = 384 bits** (Goldilocks) | Same S-box; 12-element / 6-element capacity ($\ge 371$ bits) | High-margin algebraic profile with $\ge 123$-bit collision resistance even under unconstrained BHT $O(2^{n/3})$ quantum collision search. |
| `blake3` | Standard BLAKE3-256 Merkle tree & XOF transcript | **256 bits** (32 bytes) | 7-round ARX compression | Fast conservative non-algebraic leaf/outer commitment (ideal for WASM verification). |
| `sha256` | Standard FIPS 180-4 SHA-256 Merkle tree & transcript | **256 bits** (32 bytes) | 64-round Merkle–Damgård | Maximum conservatism; exact cryptographic parity with Chronolog CAS (`cas:sha256-...`) and `chronolog-cas-map/v1`. |

### 1.5 Post-Quantum Soundness Analysis & Parameter Matrix

Consistent with Chronolog's [post-quantum qualification rules](file:///home/werg/chronolog/docs/POST_QUANTUM_CRYPTOGRAPHY.md), soundness targets are stated explicitly across **conjectured**, **provable (Johnson bound)**, and **quantum (QROM)** attack models without conflating classical and quantum query costs:

1. **Hash Preimage, Grinding & Collision Bounds (Quantum vs. Classical):**
   * **Preimage / Second-Preimage (Grover):** For an $n$-bit hash ($n \ge 256$), Grover search requires $\Theta(2^{n/2}) \ge 2^{128}$ quantum queries.
   * **Fiat-Shamir Grinding (`powBits = w`):** A classical prover invests $2^w$ hash evaluations; a quantum adversary using Grover finds a $w$-bit PoW nonce in $O(2^{w/2})$ quantum queries. Therefore, `powBits = w` contributes **at most $\lfloor w/2 \rfloor$ bits** of post-quantum grinding soundness (e.g., `powBits = 20` adds $10$ bits PQ, `powBits = 24` adds $12$ bits PQ).
   * **Collision Resistance (Merkle Binding):** Classical birthday bound is $2^{n/2} = 2^{128}$ for $n = 256$. Unconstrained quantum BHT collision search requires $O(2^{n/3})$ queries and $O(2^{n/3})$ quantum RAM ($\approx 2^{85.3}$ for 256-bit, $\approx 2^{123.7}$ for 371-bit `poseidon2-384`), while memory/depth-bounded CNS quantum attacks cost $\ge 2^{2n/5} \approx 2^{102.4}$ to $2^{128}$ gates at NIST `MAXDEPTH` $\le 2^{64}$. Outer L1 settlements that demand BHT-free collision margin select `poseidon2-384` or `sha256` + `whir-pq-provable`.
2. **Reed-Solomon Proximity Gap & Query Soundness:**
   For Reed-Solomon code rate $\rho = 2^{-B}$ (blowup factor $2^B$):
   * **Conjectured capacity bound:** Proximity gap holds up to $\delta < 1 - \rho$; each query contributes $B = -\log_2(\rho)$ bits.
   * **Provable Johnson bound (Ben-Sasson–Carmon–Ishai–Kopparty–Saraf):** Proven unconditionally up to $\delta < 1 - \sqrt{\rho}$; each query contributes $B/2 = -\frac{1}{2}\log_2(\rho)$ bits.
   * **Unique decoding bound:** Proven trivially up to $\delta < (1 - \rho)/2$; each query contributes $-\log_2((1+\rho)/2)$ bits.
   * **QROM Fiat-Shamir (BCS) amplification:** Under the Quantum Random Oracle Model, a $Q$-query adversary amplifies per-round soundness error $\epsilon_{\text{rbr}}$ to $O(Q^2 \cdot \epsilon_{\text{rbr}})$. Because WHIR/FRI query soundness is checked across a single combined query challenge per round, setting query soundness $\ge 128$ bits + field soundness $\ge 128\text{--}220$ bits achieves **$\ge 128$-bit classical soundness and $\ge 100\text{--}128$-bit practical PQ soundness** under NIST `MAXDEPTH` $\le 2^{64}$ (where $Q_{\text{sequential}} \le 2^{64}$).
3. **Normative Security Profiles (`securityProfile` in `chronolog-stark-vk/v1`):**

| Security Profile | PCS | Field Profile | Outer Hash | Initial Blowup $2^B$ ($\rho_0$) | Folding Factor | `powBits` (PQ bits) | Query Count (Round 0 / Total WHIR or FRI) | Soundness Claim |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `whir-pq-standard` | `whir-v1` | `babybear-ext5` or `koalabear-ext8` | `blake3` or `poseidon2-256` | $2^3$ ($\rho_0 = 1/8$) | $k = 4$ (rate halves/round) | $20$ ($10$b PQ) | $40$ (r0) + $30$ (r1) + $24$ (r2) + $20$ (r3) | $\ge 128$-bit conjectured proximity gap (PQ-adjusted grinding); $\ge 128$-bit field soundness. Default Mainnet profile. |
| `whir-pq-provable` | `whir-v1` | `koalabear-ext8` or `goldilocks-ext3` | `sha256` or `blake3` | $2^3$ ($\rho_0 = 1/8$) | $k = 4$ (rate halves/round) | $24$ ($12$b PQ) | $78$ (r0) + $58$ (r1) + $47$ (r2) + $39$ (r3) | $\ge 128$-bit **provable Johnson bound** (PQ-adjusted grinding); zero algebraic-hash assumption on outer tree; $\ge 164$-bit field soundness. |
| `fri-pq-fallback` | `fri-v1` | `goldilocks-ext3` or `koalabear-ext8` | `sha256` or `blake3` | $2^4$ ($\rho_0 = 1/16$) | $k = 2$ | $24$ ($12$b PQ) | $58$ queries (Johnson bound at $\rho = 1/16$: $2\text{ bits/q} \times 58 + 12 = 128$) | $\ge 128$-bit **provable Johnson bound** classical FRI fallback; zero WHIR assumption. |

*(For reference, without grinding (`powBits = 0`), required query counts at $\rho = 1/8$ are $43$ conjectured / $86$ Johnson / $155$ unique-decoding; at $\rho = 1/16$, $32$ conjectured / $64$ Johnson / $141$ unique-decoding.)*

### 1.6 Canonical CBOR Record Formats & Domain-Separated Transcript

All ZK records are stored in Chronolog CAS as canonical CBOR (`@chronolog/canonical`), keyed by `cas:sha256-<64-hex>`.

#### 1.6.1 `chronolog-stark-vk/v1`

A verifying key is an immutable, content-addressed descriptor pinning every cryptographic parameter, the circuit/program identity, and (for formally verified circuits) the on-log Lean 4 proof certificate reference:

```ts
type StarkVerifyingKeyV1 = [
  format: 'chronolog-stark-vk/v1',
  body: {
    /** Fixed schema version. MUST be 1. */
    version: 1
    /** Canonical circuit identifier. */
    circuitKind:
      | 'qc-mldsa65-agg'
      | 'l2-validity-zkvm'
      | 'shielded-note-transfer'
      | 'custom-air'
    /** Closed PQ security profile. */
    securityProfile: 'whir-pq-standard' | 'whir-pq-provable' | 'fri-pq-fallback'
    /** Polynomial commitment protocol. */
    pcs: 'whir-v1' | 'fri-v1'
    /** Approved PQ finite field + extension profile. */
    fieldProfile: 'babybear-ext5' | 'koalabear-ext8' | 'goldilocks-ext3'
    /** Outer Merkle & transcript hash profile (inner recursion may use poseidon2-256). */
    hashProfile: 'poseidon2-256' | 'poseidon2-384' | 'blake3' | 'sha256'
    /** Explicit PCS parameters checked against securityProfile minimums. */
    pcsParams: {
      logInitialBlowup: number        // 2..=4 (B where rho_0 = 2^-B)
      logMaxTraceDegree: number       // 10..=26 (max trace rows 2^d)
      foldingFactors: number[]        // per-round folding exponents k_i (len <= 16)
      queriesPerRound: number[]       // WHIR per-round queries (or [q] for FRI)
      oodSamples: number              // out-of-domain samples per round (>= 2 for WHIR)
      powBits: number                 // Fiat-Shamir grinding bits (0..=28)
      soundnessBasis: 'conjectured' | 'johnson-provable'
    }
    /**
     * Exact cryptographic digest of the compiled AIR constraints / preprocessed
     * columns (or pinned zkVM ELF image ID for 'l2-validity-zkvm').
     */
    programDigest: Uint8Array         // 32 bytes
    /** Preprocessed Merkle commitment root (fixed selector / lookup tables). */
    preprocessedRoot: Uint8Array      // 32 bytes
    /** Expected canonical CBOR byte length bounds for public inputs. */
    publicInputSchema: {
      codecTag: 'chronolog-ledger/stark-pub/v1'
      minBytes: number
      maxBytes: number
      fieldCount: number              // number of top-level canonical fields
    }
    /**
     * Optional CAS ref to a `chronolog-proof-cert/v1` verified by `nanoda-lean4.wasm`
     * in `$seals.specs`, proving soundness & completeness of this AIR/program.
     * REQUIRED for constitutional activation in `$seals.specs` (§3.2).
     */
    proofCertRef: string | null       // "cas:sha256-<64-hex>" | null
  },
]
```

**Deterministic validation rules for `chronolog-stark-vk/v1`:**
* Reject with `zk:unsupported_vk` if `format !== 'chronolog-stark-vk/v1'`, `version !== 1`, any enum field is outside the whitelists above, `pcsParams` falls below the minimum security floor of `securityProfile` (e.g., insufficient queries or `powBits` for $\ge 128$-bit target), `programDigest.length !== 32`, `preprocessedRoot.length !== 32`, or encoded CBOR length exceeds `MAX_VK_BYTES` (64 KiB).
* The canonical VK identifier is `vkId = computeCasHash(encodeCanonicalCbor(vk))` (`cas:sha256-<64-hex>`).

#### 1.6.2 `chronolog-stark-proof/v1`

```ts
type StarkProofV1 = [
  format: 'chronolog-stark-proof/v1',
  body: {
    version: 1
    /** Exact CAS reference to the pinned `chronolog-stark-vk/v1`. */
    vkRef: string                     // "cas:sha256-<64-hex>"
    /**
     * Exact canonical CBOR encoding of the circuit's typed public inputs.
     * MUST match `publicInputsDigest` and the caller's expected public inputs.
     */
    publicInputsCbor: Uint8Array
    /**
     * Domain-separated public-input commitment:
     * SHA-256("chronolog-ledger/stark-pub/v1" || encodeCanonicalCbor({
     *   vkRef, circuitKind, publicInputsCbor
     * }))
     */
    publicInputsDigest: Uint8Array    // 32 bytes
    /**
     * Canonical binary STARK proof payload (fixed big-endian header +
     * commitments + OOD evaluations + sumcheck/WHIR or FRI rounds +
     * PoW nonces + Merkle authentication paths).
     */
    proofBytes: Uint8Array
  },
]
```

#### 1.6.3 Domain-Separated Fiat-Shamir Transcript (`chronolog-ledger/stark-pub/v1`)

Both prover and verifier initialize the Fiat-Shamir challenger identically using the frozen domain prefix `chronolog-ledger/stark-pub/v1`:

1. **Transcript seed (`T_0`):**
   ```text
   seed_bytes = hashDomain(
     "chronolog-ledger/stark-pub/v1",
     encodeCanonicalCbor({
       purpose: "transcript-init",
       vkRef: vkIdBytes32,
       circuitKind: vk.circuitKind,
       securityProfile: vk.securityProfile,
       pcs: vk.pcs,
       fieldProfile: vk.fieldProfile,
       hashProfile: vk.hashProfile,
       programDigest: vk.programDigest,
       preprocessedRoot: vk.preprocessedRoot,
       publicInputsDigest: proof.publicInputsDigest
     })
   )
   ```
2. **Sponge / Hash instantiation:**
   * If `hashProfile` is `sha256` or `blake3`: duplex transcript state `H_i = Hash(H_{i-1} || label_byte || len_u32_be || msg)` initialized with `H_0 = seed_bytes`. Challenges are squeezed via counter-mode `Hash(H_i || 0xFF || ctr_u32_be)` and reduced into $\mathbb{F}_p$ via **rejection sampling** (masking to $\lceil \log_2 p \rceil$ bits and rejecting $\ge p$) — never biased modulo reduction.
   * If `hashProfile` is `poseidon2-256` or `poseidon2-384`: absorb `seed_bytes` packed as canonical little-endian 31-bit/64-bit field elements (8-bit-safe chunking: 3 bytes per 31-bit limb or 7 bytes per 64-bit limb so every chunk is strictly $< p$), permute, and squeeze challenges natively from the sponge rate.
3. **Strict absorption order:**
   `T_0` → main trace Merkle root → lookup/permutation challenge $\beta, \gamma$ → auxiliary trace root → AIR constraint-folding challenge $\alpha$ → quotient polynomial commitment root → OOD evaluation point(s) $z \in \mathbb{E}$ → claimed OOD evaluations → WHIR/FRI folding rounds $r = 0 \dots R-1$ (absorb round root → verify `powBits` PoW witness → squeeze folding challenges & shift-query indices → verify Merkle paths) → final low-degree polynomial coefficients → algebraic identity check.
4. Any mismatch between the transcript-computed `publicInputsDigest` and the caller-supplied `public_inputs_bytes` fails immediately with `zk:public_input_mismatch`.

---

## 2. Deterministic On-Log Verifier (`chronolog:zk` Host Intrinsic)

To guarantee that every full replica, light client, browser tab, and Cloudflare Worker produces **bit-for-bit identical verification verdicts and identical fuel debits**, `chronolog:zk` runs as a **Tier-1 deterministic WASM verifier intrinsic** registered through Upstream Hook **UP-1** (`@chronolog/records` + `@chronolog/materializer`).

### 2.1 Tier-1 Determinism & `wasm32-unknown-unknown` Build Contract

The verifier engine (`chronolog-zk-verifier`) obeys every Chronolog Tier-1 WASM rule:

* **Pure Rust `no_std` + `alloc`:** Compiles to `wasm32-unknown-unknown` with `opt-level = 3`, `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`, and a fixed allocator (`talc` / bump arena with deterministic OOM cap).
* **Zero floating-point instructions:** Verified at build time and at load time by Chronolog's `chronolog-wasm/v2` `'ledger-strict'` validator (`forbidFloats: true`). Any `f32`/`f64` opcode rejects the verifier artifact with `wasm2:float_forbidden`.
* **Zero host-native code & zero ambient capabilities:** Imports **zero** WASI syscalls, zero clocks, zero RNG, zero threads, zero SIMD nondeterminism (optional `simd128` only if restricted to strictly deterministic integer instructions; default release targets baseline MVP + `sign-ext` + `mutable-globals` + `bulk-memory` for maximum cross-engine parity).
* **Reproducible build & pinning:** Built with a pinned Rust toolchain (`rust-toolchain.toml` + Nix/Docker hermetic build) producing a deterministic `.wasm` binary whose SHA-256 digest is pinned in `chronolog-wasm-manifest/v2` and the host runtime intrinsic manifest (exact same deployment pattern as Chronolog's `authority-jet.wasm`).
* **Cross-engine parity:** Must produce bit-for-bit identical return codes and fuel counts across Node.js (V8), Chromium (V8), and Cloudflare `workerd`.

### 2.2 Exact Host Syscall ABI (`chronolog:zk`)

Under `chronolog-wasm/v2` (Spec 02 / UP-1), contracts import the `chronolog:zk` host module. The host runtime intercepts these calls, charges deterministic fuel upfront, resolves `vk_ref` from the session's scoped CAS (faulting with `CasMissingNodeError` / `hydrateCasRead` if not yet in RAM), and invokes the pinned `chronolog-zk-verifier.wasm` instance in an isolated memory arena.

#### Low-Level WASM Import ABI (`module = "chronolog:zk"`)

```wat
;; Verify a canonical `chronolog-stark-proof/v1` against a pinned `chronolog-stark-vk/v1`
;; and expected canonical CBOR public inputs.
;;
;; Parameters (linear memory offsets & byte lengths):
;;   vk_ref_ptr, vk_ref_len       : UTF-8 "cas:sha256-<64-hex>" (exact 75 bytes) OR raw 32-byte digest
;;   proof_ptr, proof_len         : Canonical CBOR `chronolog-stark-proof/v1` bytes
;;   pub_ptr, pub_len             : Expected canonical CBOR public inputs bytes
;;
;; Return value (i32 status code):
;;    1  => Proof VALID and public inputs match exact digest
;;    0  => Reserved (never returned; all failures return negative error codes)
;;   -1  => zk:invalid_proof
;;   -2  => zk:unsupported_vk
;;   -3  => zk:public_input_mismatch
;;   -4  => vm:fuel_exhausted (also latches FuelMeter.exhausted = true)
(import "chronolog:zk" "zk_verify"
  (func $zk_verify
    (param $vk_ref_ptr i32) (param $vk_ref_len i32)
    (param $proof_ptr i32)  (param $proof_len i32)
    (param $pub_ptr i32)    (param $pub_len i32)
    (result i32)))

;; Inspect a pinned VK's circuitKind, securityProfile, and programDigest without running a proof.
;; Writes canonical CBOR summary into out_ptr (<= out_cap); returns bytes written or negative error code.
(import "chronolog:zk" "zk_vk_info"
  (func $zk_vk_info
    (param $vk_ref_ptr i32) (param $vk_ref_len i32)
    (param $out_ptr i32)    (param $out_cap i32)
    (result i32)))
```

#### High-Level Rust / CTIR Contract Binding

```rust
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ZkError {
    InvalidProof = -1,        // maps to "zk:invalid_proof"
    UnsupportedVk = -2,       // maps to "zk:unsupported_vk"
    PublicInputMismatch = -3, // maps to "zk:public_input_mismatch"
    FuelExhausted = -4,       // maps to "vm:fuel_exhausted"
}

/// Deterministic, side-effect-free STARK verification intrinsic.
/// Returns `Ok(true)` strictly when the proof cryptographically verifies under `vk_ref`
/// for the exact `public_inputs_bytes`. Never returns `Ok(false)`; invalid proofs return
/// `Err(ZkError::InvalidProof)` so callers cannot accidentally ignore a boolean.
pub fn zk_verify(
    vk_ref: &[u8],
    proof_bytes: &[u8],
    public_inputs_bytes: &[u8],
) -> Result<bool, ZkError>;
```

**Public-input binding invariant:** `zk_verify` parses `proof_bytes` as `chronolog-stark-proof/v1`, asserts `proof.vkRef == vk_ref`, asserts exact byte equality `proof.publicInputsCbor == public_inputs_bytes`, recomputes `expectedDigest = hashDomain("chronolog-ledger/stark-pub/v1", ...)`, and asserts `proof.publicInputsDigest == expectedDigest`. Any mismatch returns `zk:public_input_mismatch` before executing STARK verification math.

### 2.3 Deterministic Fuel & Gas Cost Schedule

Every `zk_verify` invocation is charged **deterministically** against Chronolog's `FuelMeter` (and mapped 1:1 into Spec 02's `$fees` gas units via the on-log `CostSchedule`) using **only** publicly parsed VK parameters and input byte lengths — never wall-clock time or witness-dependent branches:

$$\text{Fuel}(\text{vk}, \text{proof}, \text{pub}) = F_{\text{base}} + F_{\text{parse}}(\text{proof\_len}) + F_{\text{pub}}(\text{pub\_len}) + F_{\text{ood}}(d_{\text{ext}}, s_{\text{ood}}) + \sum_{r=0}^{R-1} \Big( F_{\text{round}} + q_r \cdot \big( \text{depth}_r \cdot F_{\text{hash}}(h) + 2^{k_r} \cdot F_{\text{fold}}(f) \big) \Big) + F_{\text{pow}}(\text{powBits})$$

**Two-phase upfront charging (anti-DoS):**
1. **Header pre-charge:** Before decoding CBOR beyond the outer envelope, charge `F_base + F_parse(proof_len) + F_pub(pub_len)`. If fuel is insufficient, abort immediately with `vm:fuel_exhausted` (`ledger:gas_limit_exceeded` at the tx boundary).
2. **Full verification charge:** Immediately after loading and validating `chronolog-stark-vk/v1`, compute the exact full formula above and debit the remaining fuel **before** executing the cryptographic verifier. Thus an invalid proof pays the exact same deterministic fuel as a valid proof, eliminating asymmetric DoS attacks where adversaries flood validators with malformed proofs.

**Reference Fuel Constants (calibrated to `1 fuel unit ≈ 1 metered WASM op`, `$fees` gas = `ceil(fuel / 10)`):**

| Term | Cost Constant (Fuel Units) | Notes |
| :--- | :---: | :--- |
| $F_{\text{base}}$ | `250_000` | Arena init, VK decode, transcript init |
| $F_{\text{parse}}(\text{len})$ | `4 * len` | Canonical CBOR validation + bounds scan |
| $F_{\text{pub}}(\text{len})$ | `64 * ceil(len / 32)` | `chronolog-ledger/stark-pub/v1` SHA-256 absorption |
| $F_{\text{hash}}(\text{blake3})$ | `1_200` | Per Merkle compression node |
| $F_{\text{hash}}(\text{sha256})$ | `1_600` | Per Merkle compression node |
| $F_{\text{hash}}(\text{poseidon2-256})$ | `2_400` | Per Merkle 2-to-1 sponge permutation in WASM32 |
| $F_{\text{hash}}(\text{poseidon2-384})$ | `3_400` | Per Merkle 2-to-1 wide sponge permutation |
| $F_{\text{fold}}(\text{babybear-ext5})$ | `480` | Per folded leaf evaluation in $\mathbb{F}_{p^5}$ |
| $F_{\text{fold}}(\text{koalabear-ext8})$ | `820` | Per folded leaf evaluation in $\mathbb{F}_{p^8}$ |
| $F_{\text{fold}}(\text{goldilocks-ext3})$ | `640` | Per folded leaf evaluation in $\mathbb{F}_{p^3}$ |
| $F_{\text{ood}}(d_{\text{ext}}, s_{\text{ood}})$ | `15_000 * d_ext * s_ood` | Out-of-domain polynomial evaluation & AIR check |
| $F_{\text{round}}$ | `35_000` | Per WHIR/FRI round sumcheck + transcript squeeze |
| $F_{\text{pow}}(\text{powBits})$ | `5_000` | Single hash check of the PoW nonce (verifier work is $O(1)$) |

### 2.4 Strict Size Caps & Canonical Error Codes

To bound memory allocation inside `wasm32-unknown-unknown` (and Cloudflare Workers' 128 MB isolate cap), `chronolog:zk` enforces hard protocol ceilings:

| Limit Constant | Hard Maximum | Failure Code |
| :--- | :---: | :--- |
| `MAX_VK_BYTES` | `65_536` bytes (64 KiB) | `zk:unsupported_vk` |
| `MAX_PROOF_BYTES` | `524_288` bytes (512 KiB) | `zk:invalid_proof` |
| `MAX_PUBLIC_INPUTS_BYTES` | `16_384` bytes (16 KiB) | `zk:public_input_mismatch` |
| `MAX_WHIR_ROUNDS` | `16` rounds | `zk:unsupported_vk` |
| `MAX_QUERIES_TOTAL` | `512` total queries | `zk:unsupported_vk` |
| `MAX_MERKLE_DEPTH` | `30` levels | `zk:unsupported_vk` |
| `MAX_OOD_SAMPLES` | `8` samples per round | `zk:unsupported_vk` |
| `MAX_POW_BITS` | `28` bits | `zk:unsupported_vk` |
| `VERIFIER_MAX_HEAP_BYTES` | `8_388_608` bytes (8 MiB) | `zk:invalid_proof` |

**Normative Error Code Mapping (strictly using frozen `00-ARCHITECTURE.md` §5.4 codes):**
* `zk:unsupported_vk` — Unknown `vkRef` (missing in CAS after hydration), malformed `chronolog-stark-vk/v1`, disallowed classical curve / non-whitelisted field / hash / PCS, or `pcsParams` below the profile's 128-bit PQ floor.
* `zk:public_input_mismatch` — `proof.vkRef !== vkRef`, `proof.publicInputsCbor !== public_inputs_bytes`, `proof.publicInputsDigest` mismatch, or `publicInputsCbor` fails circuit schema validation.
* `zk:invalid_proof` — Malformed `chronolog-stark-proof/v1` CBOR, oversized proof, invalid PoW nonce, invalid Merkle authentication path, failed OOD / sumcheck / WHIR / FRI algebraic check, or verifier arena exhaustion.
* `zk:nullifier_spent` — Returned by the shielded pool reducer (Circuit 3) when a verified proof attempts to spend a nullifier already present in the on-log `chronolog-cas-map/v1` nullifier set.
* `vm:fuel_exhausted` / `ledger:gas_limit_exceeded` — Deterministic fuel/gas budget exhausted before or during `zk_verify`.

---

## 3. Circuit Verification with Off-the-Shelf Lean 4 Tools (`clean` / `zkLean`)

A cryptographically sound STARK backend (`Plonky3 + WHIR`) guarantees only that the prover knows a trace satisfying the circuit's polynomial constraints; it does **not** prevent under-constrained AIR bugs (where a malicious prover fabricates an arbitrary witness satisfying incomplete constraints). `chronolog-ledger` closes this gap by formally verifying custom circuits in **Lean 4** using off-the-shelf verification frameworks and pinning the resulting proof certificates directly on-log.

### 3.1 Verification Pipeline: `clean` (Custom Plonky3 AIRs) & `zkLean` (Lookup / zkVM Circuits)

| Target Circuit Layer | Lean 4 Tooling | What Is Formally Proved |
| :--- | :--- | :--- |
| **Custom Plonky3 AIR gadgets** (Circuit 1 ML-DSA-65 NTT/hint/power-sum chips; Circuit 3 shielded note commitment, nullifier, Merkle inclusion, and checked `U256` conservation chips) | **`clean`** (zkSecurity Lean 4 circuit DSL & Plonky3 AIR exporter) | 1. **Soundness:** $\forall \text{trace}, \text{pub}.\ \text{AirConstraints}(\text{trace}, \text{pub}) \implies \text{Spec}(\text{pub}, \text{extract}(\text{trace}))$.<br>2. **Completeness:** $\forall \text{pub}, w.\ \text{Spec}(\text{pub}, w) \implies \text{AirConstraints}(\text{witnessGen}(\text{pub}, w), \text{pub})$.<br>3. **No field wrap-around:** Every `U256` / `U128` limb decomposition is range-checked so $\sum_i a_i \in [0, 2^{256})$ without modular wrap in $\mathbb{F}_p$. |
| **Lookup tables & RISC-V zkVM ISA constraints** (Circuit 2 `riscv32im` instruction semantics, SHA-256 / Keccak-f[1600] precompile tables, Jolt/SP1/OpenVM lookup arguments) | **`zkLean`** (Lean 4 formalization of lookup-based zkVM & R1CS/AIR constraints) | 1. **ISA refinement:** Every `riscv32im` opcode constraint table refines the formal RISC-V specification.<br>2. **Precompile equivalence:** SHA-256, Keccak-f[1600], and NTT chip constraints match the executable Lean 4 reference functions.<br>3. **Guest contract properties:** Combined with Spec 01 (`CTIR` or `no_std` Rust via `Charon` + `Aeneas`), the L2 batch executor's asset conservation and state-root transition invariants are proved end-to-end. |

**Deterministic AIR-to-VK binding (`programDigest`):**
1. The `clean` Lean 4 source compiles directly to a deterministic canonical Plonky3 AIR constraint AST (both Rust AIR implementation and canonical CBOR constraint descriptor).
2. `vk.programDigest` commits to the SHA-256 hash of that canonical AIR descriptor (or, for Circuit 2, the exact deterministic zkVM ELF binary + pinned zkVM prover version digest).
3. Therefore, a single Lean 4 proof theorem binds the exact polynomial identities checked by `chronolog-zk-verifier.wasm` — there is no manual hand-translation gap between the proved Lean model and the compiled Rust circuit.

### 3.2 Proof-Carrying Verifying Keys in `$seals.specs`

Every canonical verifying key activated for consensus, L2 settlement, or shielded pools is committed alongside its machine-checked Lean 4 certificate in `$seals.specs` (shared with Spec 01 & Spec 06):

```ts
// Entry pinned inside `$seals.specs.zkVerifyingKeys[vkId]`
interface SealedZkSpecEntry {
  vkRef: string                    // CAS ref to `chronolog-stark-vk/v1`
  circuitKind: 'qc-mldsa65-agg' | 'l2-validity-zkvm' | 'shielded-note-transfer' | 'custom-air'
  programDigest: string            // 64-hex matching vk.programDigest
  proofCertRef: string             // CAS ref to `chronolog-proof-cert/v1` (Spec 01)
  verifierTool: 'clean-lean4' | 'zklean-lean4'
  theoremName: string              // e.g. "Chronolog.ZK.ShieldedNote.soundness_and_completeness"
  sealedAtHeight: number
  immutable: true                  // enforced monotonically by `$seals`
}
```

**On-log admission rule:** When `$gov` proposes installing or upgrading a `chronolog-stark-vk/v1` in `$seals.specs`, the governance reducer:
1. Validates `chronolog-stark-vk/v1` via `chronolog:zk.zk_vk_info` (rejecting invalid or non-PQ VKs with `zk:unsupported_vk`).
2. Loads `vk.proofCertRef` (`chronolog-proof-cert/v1`) and runs Chronolog's on-log `nanoda-lean4.wasm` type-checker (Spec 01) to confirm that the exported Lean 4 proof term proves `theoremName` for the exact `vk.programDigest` with zero `sorry` / custom axioms.
3. Seals the binding permanently in `$seals.specs`. Downstream reducers (`$peers`, `$l2`, `$assets`) accept proofs ONLY under `vkRef`s currently sealed in `$seals.specs` for the expected `circuitKind`.

---

## 4. Three Canonical PQ ZK Proof Systems

### 4.1 Circuit 1 — ML-DSA-65 Quorum-Certificate Aggregation (`qc-mldsa65-agg`)

#### 4.1.1 Motivation: Solving PQ Light-Client Bandwidth Explosion

In Chronolog's pure PQ baseline, each FIPS 204 ML-DSA-65 signature is **3,309 bytes** and each public key is **1,952 bytes**. A raw stake-weighted BFT quorum certificate (`chronolog-pos-consensus/v1`, Spec 03) for $N = 100$ validators requires $\ge 67 \times 3{,}309 \approx 222\text{ KB}$ of signatures alone; for $N = 1{,}000$ validators, raw signatures exceed **2.2 MB per block header** (and over 5.2 MB if keys are transmitted), making browser/mobile light clients and cross-log `$peers` verification impractical.

Circuit 1 compresses any $N$-validator ML-DSA-65 quorum certificate into **one constant-size (~95–155 KB) WHIR STARK proof** verifiable in milliseconds inside `chronolog:zk`.

#### 4.1.2 Exact Public Inputs

Encoded as canonical CBOR (`publicInputsCbor`) and bound via `chronolog-ledger/stark-pub/v1`:

```ts
interface QcMldsa65AggPublicInputs {
  logId: Uint8Array            // 32 bytes: canonical genesis hash of the source log
  contractId: Uint8Array       // 32 bytes: ConsensusContract identity hash
  epoch: number                // u64 safe integer: staking epoch index
  height: number               // u64 safe integer: settled block/batch height
  statementHash: Uint8Array    // 32 bytes: SHA-256 of settled statement (stateRoot + partitionRoots)
  validatorSetRoot: Uint8Array // 32 bytes: Merkle root of `$staking` epoch validator snapshot
  totalPower: Uint8Array       // 16 bytes (u128 big-endian): total bonded voting power in epoch
  signedPower: Uint8Array      // 16 bytes (u128 big-endian): accumulated signing power proved
}
```

#### 4.1.3 In-Circuit Relation (Proved Statement)

Given private witness `{ (validatorIndex_j, pubKey_j[1952], votingPower_j, merklePath_j, signature_j[3309]) }_{j=1}^{k}`, the circuit proves:

1. **Exact vote message construction:**
   Reconstructs the canonical signed vote payload for every signer:
   ```text
   vote_msg = hashDomain(
     "chronolog-ledger/pos-vote/v1",
     encodeCanonicalCbor({ logId, contractId, epoch, height, statementHash })
   )
   ```
2. **Validator set membership (`$staking` epoch snapshot):**
   For every $j \in \{1, \dots, k\}$, verifies a canonical Merkle inclusion proof of leaf `(validatorIndex_j, SHA-256(pubKey_j), votingPower_j)` against `validatorSetRoot`.
   *(The epoch snapshot tree in `$staking` is a fixed-depth balanced binary Merkle tree sorted by `validatorIndex` in $[0, 2^{16})$, hashed with the circuit's `hashProfile` and also cross-committed by SHA-256 in the `$staking` epoch header so `$peers` light clients verify one 32-byte `validatorSetRoot`.)*
3. **Strict duplicate-signer prevention:**
   Enforces strictly ascending validator indices across the entire aggregated set:
   $$\forall j \in \{1, \dots, k-1\}:\quad \text{validatorIndex}_j < \text{validatorIndex}_{j+1}$$
   This guarantees mathematically (in $O(1)$ constraints per signer) that no validator's voting power can ever be double-counted.
4. **Exact FIPS 204 ML-DSA-65 signature verification:**
   For each signer $j$, executes the exact NIST FIPS 204 ML-DSA-65 `Verify` algorithm with fixed external context `"chronolog/ML-DSA-65/v1"` (`ctx_len = 22`):
   * Unpacks $\rho, t_1$ from `pubKey_j` (1,952 bytes) and $\tilde{c}, z, h$ from `signature_j` (3,309 bytes), rejecting any non-canonical encoding or out-of-range hint indices ($\omega = 55$, strict ascending hint indices per polynomial).
   * Checks $\|z\|_\infty < \gamma_1 - \beta$ ($\gamma_1 = 2^{19}$, $\beta = 196$, bound $= 524{,}092$).
   * Computes $\text{tr} = \text{SHAKE256}(\text{pubKey}_j, 64)$, $\mu = \text{SHAKE256}(\text{tr} \parallel 0x00 \parallel 0x16 \parallel \text{"chronolog/ML-DSA-65/v1"} \parallel \text{vote\_msg}, 64)$ using the Keccak-f[1600] AIR chip.
   * Expands matrix $\hat{A} \in R_q^{6 \times 5}$ ($q = 8{,}380{,}417$, $n = 256$) via `ExpandA` (SHAKE128) and challenge polynomial $c$ via `SampleInBall` ($\tau = 49$).
   * Computes $w'_{\text{Approx}} = \text{NTT}^{-1}(\hat{A} \cdot \text{NTT}(z) - \text{NTT}(c) \cdot \text{NTT}(t_1 \cdot 2^{13})) \bmod q$ using dedicated modular NTT AIR chips over $q = 8{,}380{,}417$.
   * Applies `UseHint(h, w'_Approx)` with $\gamma_2 = (q-1)/32 = 261{,}888$ to recover $w'_1$, packs $w'_1$, and verifies $\tilde{c} = \text{SHAKE256}(\mu \parallel \text{Encode}(w'_1), 48)$.
5. **Exact BFT Supermajority Arithmetic:**
   Computes $\text{signedPower} = \sum_{j=1}^{k} \text{votingPower}_j$ with checked `u128` addition (no overflow, $\text{signedPower} \le \text{totalPower}$, $\text{totalPower} > 0$) and enforces the exact integer supermajority inequality:
   $$\text{signedPower} \times 3 > \text{totalPower} \times 2$$

#### 4.1.4 Recursive Tree Aggregation Topology ($N = 100\text{–}1{,}000+$ Validators)

Proving 670+ ML-DSA-65 verifications (each dominated by ~70 Keccak-f[1600] permutations for `ExpandA` + $\mu$ + $w'_1$ and 6×5 NTTs) in one monolithic AIR trace would exceed practical single-node latency. Circuit 1 therefore uses a **bounded 2- or 3-level recursive WHIR aggregation tree**:

```mermaid
flowchart TD
    L1["Leaf Batch 1\n8 ML-DSA-65 sigs\ninterval [i_0, i_7]\nsum P_1"] --> M1["Internal Node 1\nVerify 4-8 Leaf Proofs\nCheck disjoint sorted intervals\nSum P = Σ P_c"]
    L2["Leaf Batch 2\n8 ML-DSA-65 sigs\ninterval [i_8, i_15]\nsum P_2"] --> M1
    L3["Leaf Batch ..."] --> M2["Internal Node 2\nVerify 4-8 Leaf Proofs\nCheck disjoint sorted intervals"]
    M1 --> R["Root Finalizer\nVerify Internal Proofs\nCheck signedPower*3 > totalPower*2\nOuter WHIR-PQ Proof (blake3/sha256)"]
    M2 --> R
```

* **Leaf circuit (`leaf-mldsa65-8`):** Proves $1 \le m \le 8$ ML-DSA-65 verifications over a common `(logId, contractId, epoch, height, statementHash, validatorSetRoot)` and emits a strictly ordered index interval `[minIdx, maxIdx]` plus `partialPower`. Runs in parallel across worker nodes / GPUs using `poseidon2-256` inner WHIR proofs.
* **Recursive aggregator (`agg-node`):** Verifies $2 \le c \le 8$ child proofs under the pinned inner VK, enforces strict interval disjointness `child[t].maxIdx < child[t+1].minIdx`, asserts identical `(logId, contractId, epoch, height, statementHash, validatorSetRoot)`, sums `partialPower`, and outputs `[child[0].minIdx, child[c-1].maxIdx]`.
* **Root finalizer (`qc-mldsa65-agg`):** Verifies the top-level children, enforces `signedPower * 3 > totalPower * 2` and `signedPower <= totalPower`, drops internal interval bounds from the public interface, and wraps into the outer `whir-pq-standard` or `whir-pq-provable` proof consumed by `$peers` light clients.
* **Latency:** With 16–32 parallel GPU workers, a 100-validator quorum (~67 sigs = 9 leaf batches + 2 agg nodes + 1 root) proves in **~1.8–3.5 seconds wall-clock**; a 1,000-validator quorum (~667 sigs = 84 leaf batches + 12 agg nodes + 2 mid + 1 root) proves in **~4.5–8.0 seconds wall-clock**.

---

### 4.2 Circuit 2 — L2 Validity Rollup Proofs (`l2-validity-zkvm`)

#### 4.2.1 Pure-STARK / WHIR `riscv32im` zkVM Architecture

Circuit 2 proves deterministic execution of an entire L2 sublog state transition batch using an off-the-shelf `riscv32im` zkVM (**SP1**, **OpenVM**, or **Jolt**) running **strictly in pure hash-based STARK / WHIR mode**:

* **Hard prohibition on SNARK wrapping:** The zkVM MUST terminate at its compressed hash-based STARK/WHIR receipt (`whir-pq-standard`, `whir-pq-provable`, or `fri-pq-fallback`). SP1's `groth16` / `plonk` BN254 wrap stages and any curve-based recursion are disabled at compile time and rejected by `chronolog:zk` with `zk:unsupported_vk`.
* **Guest program:** The exact L2 batch executor — compiled from either Spec 01's Lean 4 `CTIR` contracts (lowered to `no_std` Rust) or `Charon`/`Aeneas`-verified `no_std` Rust contracts targeting `riscv32im-unknown-none-elf`, linked with deterministic `chronolog-cas-map/v1`, `chronolog-state/v2`, Asset Kernel (`Vault`/`Bucket`/`Cap`), and `chronolog:math256` libraries.
* **Accelerated zkVM precompiles:** SHA-256 compression, Keccak-f[1600] (for ML-DSA-65 tx signatures inside the L2 batch), and modular NTT precompile chips (each verified via `zkLean`).
* **Deterministic ELF pinning:** `vk.programDigest` equals `SHA-256(elf_bytes || zkvm_backend_id || zkvm_isa_version)` so any byte change to the L2 runtime or pinned reducers changes the VK and requires explicit `$l2` + `$seals.specs` upgrade governance.

#### 4.2.2 Exact Public Inputs

Encoded as canonical CBOR (`publicInputsCbor`) and bound via `chronolog-ledger/stark-pub/v1`:

```ts
interface L2ValidityPublicInputs {
  l2LogId: Uint8Array                // 32 bytes: canonical genesis hash of the child L2 log
  prevStateRoot: Uint8Array          // 32 bytes: pre-batch L2 `chronolog-state/v2` root
  nextStateRoot: Uint8Array          // 32 bytes: post-batch L2 `chronolog-state/v2` root
  batchInputCommitment: Uint8Array   // 32 bytes: SHA-256 of canonical ordered L2 op batch
  daCommitment: Uint8Array           // 32 bytes: commitment matching `chronolog-da-cert/v1`
  forcedInclusionWatermark: number   // u64 safe integer: highest L1 forced-inclusion seq processed
  gasUsed: number                    // u64 safe integer: total deterministic gas consumed by batch
}
```

#### 4.2.3 In-Guest Proved Transition Invariants

Inside the `riscv32im` zkVM guest, the executor:
1. Opens the private witness batch ops and CAS Merkle witness nodes (`chronolog-cas-map/v1` + `chronolog-state/v2` sparse witness rooted at `prevStateRoot`).
2. Recomputes `batchInputCommitment` and verifies that the batch bytes open `daCommitment` (matching either hub-inline CAS blob root or erasure-coded polynomial/Merkle root from `chronolog-da-cert/v1`).
3. Verifies that every L1 forced-inclusion operation in the parent hub queue up to `forcedInclusionWatermark` is included in canonical order without censorship (matching Spec 04's escape-hatch invariant).
4. Verifies every L2 operation's ML-DSA-65 signature (or authorized account proof), `$admission` authorization, `$fees` base-fee payment, nonce monotonicity, and linear Asset Kernel conservation (`Vault`/`Bucket`/`Cap`).
5. Computes the exact resulting `chronolog-state/v2` root and asserts equality with `nextStateRoot` and exact `gasUsed` accounting.

#### 4.2.4 Integration with Spec 04's `$l2` Anchor (`'zk-final'` Finality)

When a prover submits a `chronolog-l2-anchor/v1` referencing a `chronolog-stark-proof/v1` to the parent hub's `$l2` reducer:

1. `$l2` checks that `anchor.prevStateRoot === l2Record.finalizedStateRoot`, that `anchor.daCertRef` is a valid `chronolog-da-cert/v1` matching `daCommitment`, and that `anchor.forcedInclusionWatermark` advances monotonically within the allowed L1 forced-inclusion deadline window.
2. `$l2` retrieves the L2's pinned `vkRef` (sealed in `$seals.specs` and registered on the `$l2` child entry) and constructs the exact canonical `L2ValidityPublicInputs` CBOR locally from trusted `$l2` state + anchor fields.
3. `$l2` invokes `chronolog:zk.zk_verify(vkRef, proofBytes, expectedPublicInputsCbor)`.
4. If `Ok(true)`:
   * `$l2` **immediately** advances `l2Record.finalizedStateRoot = anchor.nextStateRoot`, marks the anchor status as **`'zk-final'`** (`FinalityTier` level `5`), skips the optimistic challenge window `Δ` (`$builders` dispute game), and unlocks immediate cross-log bridge packet settlement (`chronolog-bridge-packet/v1`) and L2 → L1 withdrawals in the very same parent-hub block!
   * If `Err(e)`: the transaction deterministically rejects with `e` (`zk:invalid_proof`, `zk:public_input_mismatch`, or `zk:unsupported_vk`), leaving `$l2` state untouched.

---

### 4.3 Circuit 3 — Private Side-Log & Shielded Pool Proofs (`shielded-note-transfer`)

Circuit 3 enables **zero-trust asset movement between private encrypted Chronolog logs / key groups and public zero-trust L1 logs** (and private-to-private shielded transfers on L1) without disclosing private operations, note values, recipient identities, or private key-group material to L1 validators or blind hosts.

#### 4.3.1 Trust & Privacy Architecture (Private Side-Log ↔ Public L1)

* **Shield / Deposit (Public L1 → Private Side-Log or Shielded Pool):**
  A user locks a Spec 02 linear `Bucket(assetId, amount)` into the public L1 `$assets` shielded escrow vault and publishes one or more new `chronolog-shielded-note/v1` commitments (`cm_out`) plus a PQ STARK proof proving well-formedness and exact value conservation (`publicDeposit == Σ out_amounts + publicFee`). Private note plaintexts are encrypted strictly using Chronolog's pure PQ ML-KEM-768 (`hpke-mlkem768-aes256gcm`) or the destination private log's key-group epoch key (`hkdf-aes-256-gcm`).
* **Private Spend / Transfer (Private Side-Log / Shielded Pool → Private):**
  Spends $m_{\text{in}}$ existing notes (revealing only their unlinkable nullifiers `nf_i`) and creates $m_{\text{out}}$ new note commitments (`cm_j`), anchored to an already-finalized commitment root (either the L1 shielded commitment Merkle root OR a private side-log's settled `partitionRoot` registered in `$peers` / `$l2`), with `publicDeposit == 0 && publicWithdraw == 0`.
* **Unshield / Withdraw (Private Side-Log or Shielded Pool → Public L1):**
  Spends private note(s) anchored in a settled private log's `partitionRoot` (or L1 shielded tree), reveals nullifier(s) `nf_i`, proves conservation (`Σ in_amounts == Σ out_amounts + publicWithdraw + publicFee`), and causes the public L1 `$assets` reducer to release a freshly minted/unlocked linear `Bucket(assetId, publicWithdraw)` to the designated public L1 recipient — **without L1 ever seeing the private log's decryption key, transaction graph, or remaining private balance!**

#### 4.3.2 Canonical CAS Format: `chronolog-shielded-note/v1`

```ts
/**
 * On-log public record representing a shielded note commitment and/or
 * shielded transfer envelope stored in CAS (`chronolog-shielded-note/v1`).
 * Never contains plaintext values, owner secrets, or private group keys.
 */
type ShieldedNoteRecordV1 = [
  format: 'chronolog-shielded-note/v1',
  body: {
    version: 1
    /** Unique 32-byte note commitment `cm`. */
    commitment: Uint8Array            // 32 bytes
    /** Originating or target scope logId (genesis hash). */
    scopeLogId: Uint8Array            // 32 bytes
    /** Opaque 32-byte key-group id (or 32 zero bytes for L1 global shielded pool). */
    groupId: Uint8Array               // 32 bytes
    /**
     * Pure PQ encrypted note plaintext (`hpke-mlkem768-aes256gcm` lockbox or
     * group epoch `hkdf-aes-256-gcm` ciphertext) carrying the private NotePlaintext
     * `{ assetId, amountU256, ownerPkHash, blindingSalt, memo }` so the recipient
     * can scan and decrypt without any out-of-band channel.
     */
    encryptedNoteCiphertext: Uint8Array
    /** Suite identifier (MUST be pure PQ; classical suites rejected). */
    encryptionSuite: 'hpke-mlkem768-aes256gcm' | 'hkdf-aes-256-gcm'
  },
]
```

#### 4.3.3 Commitment & Nullifier Derivation (`chronolog-ledger/nullifier/v1`)

All commitments and nullifiers use strictly domain-separated hashing via the frozen prefix `chronolog-ledger/nullifier/v1` (instantiated with the circuit's `hashProfile`: `poseidon2-256` inside the shielded Merkle tree, or `sha256` when proving directly against a SHA-256 `chronolog-cas-map/v1` private `partitionRoot`):

1. **Owner public key hash (`ownerPkHash`):**
   * In `authMode = 'pq-hash-preimage'` (fast client/browser proving):
     ```text
     ownerPkHash = H_nf("owner-pk", ownerAuthSecret[32], nullifierSecret[32])
     ```
   * In `authMode = 'mldsa65'` (hardware/device ML-DSA-65 delegation):
     ```text
     ownerPkHash = H_nf("owner-mldsa65", SHA-256(mldsa65PubKey[1952]), nullifierSecret[32])
     ```
2. **Note commitment (`cm`, 32 bytes):**
   ```text
   cm = H_nf(
     "note-commitment",
     assetId[32],          // Spec 02 AssetId (`chronolog-ledger/asset/v1`)
     amountU256[32],       // canonical big-endian 256-bit unsigned integer
     ownerPkHash[32],
     scopeLogId[32],
     groupId[32],
     blindingSalt[32]      // 256-bit uniform CSPRNG blinding factor
   )
   ```
   *(256-bit blinding guarantees statistical hiding of note values and owners even against an unbounded quantum adversary observing `cm`.)*
3. **Nullifier (`nf`, 32 bytes):**
   ```text
   nf = H_nf(
     "nullifier",
     cm[32],
     scopeLogId[32],
     groupId[32],
     nullifierSecret[32]
   )
   ```
   Where `H_nf(purpose, ...)` is the exact canonical hash keyed by domain tag `"chronolog-ledger/nullifier/v1"` + purpose discriminator byte (`0x01` owner-pk, `0x02` owner-mldsa65, `0x03` note-commitment, `0x04` nullifier).
   * **Uniqueness & determinism:** Each note `(cm, scopeLogId, groupId)` yields exactly one deterministic `nf` for its owner.
   * **Cross-log replay immunity:** Binding `scopeLogId` and `groupId` prevents spending a note created on one private side-log on a different log or partition.
   * **Unlinkability:** Without `nullifierSecret`, `nf` is computationally indistinguishable from random to any PPT/QPT observer holding `cm` (under PRF/ROM security of Poseidon2-256 / SHA-256).

#### 4.3.4 Exact Public Inputs & In-Circuit Invariants

Circuit 3 supports fixed-arity canonical shapes `(m_in, m_out)` ∈ `{(1,2), (2,2), (4,2)}` (zero-value dummy notes with valid dummy commitments/distinct salts pad unused slots so arity never leaks real input/output counts):

```ts
interface ShieldedNoteTransferPublicInputs {
  logId: Uint8Array                  // 32 bytes: target log executing the shielded tx
  assetId: Uint8Array                // 32 bytes: single AssetId conserved by this transfer
  anchorKind: 'shielded-tree' | 'private-partition-root'
  anchorRoot: Uint8Array             // 32 bytes: finalized shielded Merkle root OR settled private `partitionRoot`
  anchorSourceLogId: Uint8Array      // 32 bytes: logId owning `anchorRoot` (self or `$peers`/`$l2` verified log)
  nullifiers: Uint8Array[]           // m_in × 32 bytes: distinct nullifiers being spent
  outputCommitments: Uint8Array[]    // m_out × 32 bytes: new note commitments created
  publicDeposit: Uint8Array          // 32 bytes (U256 BE): public L1 Bucket locked into pool (0 if none)
  publicWithdraw: Uint8Array         // 32 bytes (U256 BE): public L1 Bucket released from pool (0 if none)
  publicFee: Uint8Array              // 32 bytes (U256 BE): public L1 fee paid to `$fees`
  publicRecipientHash: Uint8Array    // 32 bytes: SHA-256 of L1 recipient address (bound into sighash to prevent front-running!)
  authMode: 'pq-hash-preimage' | 'mldsa65'
}
```

**Proved circuit constraints (formally verified in `clean`/Lean 4):**
1. **Input note well-formedness & membership:** For every input $i \in \{1, \dots, m_{\text{in}}\}$:
   * Recomputes `cm_i` from private `(assetId, amount_i, ownerPkHash_i, scopeLogId_i, groupId_i, blindingSalt_i)`.
   * If `amount_i > 0`: verifies Merkle inclusion proof of `cm_i` in `anchorRoot` (depth 32 binary Poseidon2 tree for `'shielded-tree'`, or canonical `chronolog-cas-map/v1` / `chronolog-state/v2` SHA-256 Merkle branch for `'private-partition-root'`).
   * Recomputes `nf_i` and asserts equality with public `nullifiers[i]`.
2. **Distinct nullifiers:** Asserts $\forall i < j:\ \text{nullifiers}[i] \ne \text{nullifiers}[j]$ inside the proof (in addition to on-log set checks).
3. **Output note well-formedness:** For every output $j \in \{1, \dots, m_{\text{out}}\}$, recomputes `cm_out_j` for the same `assetId` and asserts equality with public `outputCommitments[j]`.
4. **Checked `U256` value conservation (zero wrap-around):**
   Decomposes every `amount` (`in_i`, `out_j`, `publicDeposit`, `publicWithdraw`, `publicFee`) into range-checked 16-bit limbs ($16 \times 16 = 256$ bits, proving each value $\in [0, 2^{256})$), enforces mutually exclusive `publicDeposit == 0 || publicWithdraw == 0`, and proves with explicit carry propagation and zero top-bit overflow (`carry_top == 0`):
   $$\sum_{i=1}^{m_{\text{in}}} \text{in}_i + \text{publicDeposit} = \sum_{j=1}^{m_{\text{out}}} \text{out}_j + \text{publicWithdraw} + \text{publicFee} < 2^{256}$$
5. **Post-quantum ownership authorization & tx binding:**
   Computes the public transaction sighash:
   ```text
   tx_sighash = hashDomain("chronolog-ledger/stark-pub/v1", encodeCanonicalCbor({
     purpose: "shielded-spend-auth",
     logId, assetId, anchorRoot, nullifiers, outputCommitments,
     publicDeposit, publicWithdraw, publicFee, publicRecipientHash
   }))
   ```
   * Under `authMode = 'pq-hash-preimage'`: proves knowledge of `ownerAuthSecret_i` and `nullifierSecret_i` matching `ownerPkHash_i`, plus a domain-bound witness tag `H_nf("spend-auth", ownerAuthSecret_i, tx_sighash)` bound into the Fiat-Shamir transcript so the proof cannot be malleated to change `publicRecipientHash` or `publicWithdraw`!
   * Under `authMode = 'mldsa65'`: verifies an ML-DSA-65 signature by `mldsa65PubKey_i` over `tx_sighash` inside the circuit.

#### 4.3.5 On-Log Nullifier Set (`chronolog-cas-map/v1`) & Reducer Execution

Inside the settled `$assets` shielded-pool partition state, spent nullifiers are persisted in a dedicated `chronolog-cas-map/v1` map (`kind: "zk-nullifiers"`):

* **Key:** 32-byte `nf` (`64-hex`).
* **Value:** `[spentHeight, opIdBytes32]` (compact audit pointer; zero private data).
* **Atomic execution order in the shielded-pool reducer:**
  1. Verify `anchorRoot` is a known finalized root (either in the local shielded commitment root history ring buffer of depth $\ge 256$ epochs, OR a finalized `partitionRoot` of `anchorSourceLogId` attested in `$peers` / `$l2` at `FinalityTier >= 'bft-prefix'`). Unknown anchor rejects with `mesh:unknown_peer_epoch` or `mesh:invalid_state_proof`.
  2. For every `nf` in `publicInputs.nullifiers`, check membership in `chronolog-cas-map/v1("zk-nullifiers")`. If **any** `nf` already exists (or duplicates another `nf` in the same tx), immediately reject atomically with **`zk:nullifier_spent`**.
  3. Reconstruct canonical `publicInputsCbor` from the transaction and invoke `chronolog:zk.zk_verify(sealedVkRef, proofBytes, publicInputsCbor)`. Any failure rolls back with `zk:invalid_proof` / `zk:public_input_mismatch` / `zk:unsupported_vk`.
  4. Insert all `nullifiers` into `chronolog-cas-map/v1("zk-nullifiers")` ($O(\log_{16} N)$ CAS path update per nullifier; warm reads touch zero unrelated nodes).
  5. Append `outputCommitments` to the shielded commitment tree (for L1 shielded outputs) and settle linear `Bucket` flows via Spec 02's Asset Kernel (`publicDeposit` locked into shielded vault, `publicWithdraw` withdrawn into recipient's `Vault`, `publicFee` routed to `$fees`).

---

## 5. Performance Budgets, Prover Architecture & Verification Gates

### 5.1 Proof Size, WASM Verification Latency & Fuel Budgets

Measured/budgeted envelopes for `chronolog-zk-verifier.wasm` running on Node.js 22 (V8), Chromium (V8), and Cloudflare `workerd` (single-threaded, no host-native code, no floats):

| Circuit | Security Profile | Proof Size | Verifier WASM Time (Node / Chrome / `workerd`) | Deterministic Fuel Cost | `$fees` Gas Equivalent |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Circuit 1:** ML-DSA-65 QC Agg ($N = 100$–$1{,}000$ validators) | `whir-pq-standard` (`blake3`) | `95–135 KiB` | `4–8 ms` / `6–11 ms` / `8–14 ms` | `~4.8M` fuel | `480_000` gas |
| **Circuit 1:** ML-DSA-65 QC Agg | `whir-pq-provable` (`sha256`) | `190–260 KiB` | `9–16 ms` / `12–22 ms` / `16–28 ms` | `~10.2M` fuel | `1_020_000` gas |
| **Circuit 1:** ML-DSA-65 QC Agg | `fri-pq-fallback` (`sha256`) | `280–390 KiB` | `14–24 ms` / `18–32 ms` / `22–38 ms` | `~14.5M` fuel | `1_450_000` gas |
| **Circuit 2:** L2 Validity Rollup (zkVM pure-STARK) | `whir-pq-standard` (`blake3`) | `120–180 KiB` | `6–11 ms` / `8–15 ms` / `10–18 ms` | `~6.4M` fuel | `640_000` gas |
| **Circuit 2:** L2 Validity Rollup | `whir-pq-provable` (`sha256`) | `240–340 KiB` | `13–22 ms` / `17–28 ms` / `21–35 ms` | `~13.8M` fuel | `1_380_000` gas |
| **Circuit 3:** Shielded Transfer `(2,2)` (`pq-hash-preimage`) | `whir-pq-standard` (`poseidon2-256` / `blake3`) | `65–95 KiB` | `3–6 ms` / `4–8 ms` / `5–10 ms` | `~3.2M` fuel | `320_000` gas |
| **Circuit 3:** Shielded Transfer `(2,2)` | `whir-pq-provable` (`sha256`) | `145–210 KiB` | `7–13 ms` / `10–18 ms` / `13–24 ms` | `~7.1M` fuel | `710_000` gas |

**Hard operational ceilings:**
* Every `whir-pq-standard` verification MUST complete in **$< 20\text{ ms}$ on Cloudflare `workerd`** (well within Workers' 50 ms CPU budget per request) and allocate **$< 8\text{ MiB}$** of WASM linear memory.
* Every proof across all profiles MUST fit strictly under `MAX_PROOF_BYTES = 512 KiB` so it travels inside a single Chronolog operation/envelope without fragmenting consensus blocks.

### 5.2 Prover Architecture & Hardware Profiles

Provers are **completely untrusted**: a dishonest prover can withhold liveness (mitigated by open prover competition, `$builders` derivation auctions, and Spec 04's optimistic fallback + forced-inclusion escape hatch), but can **never** forge a state transition, double-spend a note, or bypass a quorum.

| Circuit | Target Prover Environment | Reference Hardware | Target Wall-Clock Proving Time |
| :--- | :--- | :--- | :--- |
| **Circuit 3:** Shielded `(2,2)` (`pq-hash-preimage`) | **Client-side** (Browser WebAssembly + WebWorkers / Native desktop & mobile) | Laptop CPU (8-core Apple M-series / Zen 4) or Browser WASM-threads | **1.5–4.0 s** native / **4.5–9.0 s** in-browser WASM (zero server trust needed; secrets never leave device!) |
| **Circuit 3:** Shielded `(2,2)` (`mldsa65`) | Client native or delegated blind prover (note: delegating requires trust only for privacy, never soundness) | 8-core CPU or consumer GPU | **4–10 s** native CPU / **< 1.5 s** consumer GPU |
| **Circuit 1:** ML-DSA-65 QC Agg ($N = 100$ / $1{,}000$) | Parallel prover cluster (validators or permissionless `$builders` aggregators) | 16–32 × GPU nodes (L40S / RTX 4090 / H100 class) | **1.8–3.5 s** ($N=100$) / **4.5–8.0 s** ($N=1{,}000$) |
| **Circuit 2:** L2 Validity Batch (100–1,000 L2 ops) | Dedicated L2 prover or permissionless `$builders` prover marketplace | 4–16 × GPU cluster (SP1 / OpenVM / Jolt pure-STARK backend) | **8–30 s** per batch (amortized across hundreds of L2 transactions) |

**Derivation compatibility:** Every L2 validity proof and QC aggregation proof can additionally be referenced as a `chronolog-drv/v2` artifact output (matching Chronolog's unified derivation model), while cryptographic acceptance on-log is governed solely by deterministic `chronolog:zk.zk_verify` execution—never by a prover's `chronolog-attestation/v1` signature.

### 5.3 Formal Soundness, Symbolic Secrecy & Cross-Platform Verification Gates

All four verification gates MUST pass in CI before any `chronolog-stark-vk/v1` is promoted to a constitutional Mainnet release:

1. **Gate 1 — Lean 4 Circuit Soundness & Completeness (`clean` / `zkLean` + `nanoda-lean4.wasm`):**
   * Zero `sorry`, zero unproven axioms beyond Lean 4's standard `propext`/`Quot.sound`/`Classical.choice` (no `Lean.ofReduceBool` / `Lean.trustCompiler`).
   * The exported `chronolog-proof-cert/v1` MUST verify cleanly inside Chronolog's on-log `nanoda-lean4.wasm` checker, matching `vk.programDigest`.
2. **Gate 2 — Symbolic Privacy & Non-Malleability (Tamarin / ProVerif):**
   * Extend Chronolog's existing `pnpm verify:crypto` suite (`specs/crypto/`) with a Tamarin / ProVerif model `shielded_notes.spthy` / `shielded_notes.pv` covering `chronolog-shielded-note/v1`:
     * **Note value & owner secrecy:** An active Dolev-Yao adversary controlling the network, L1 validators, and blind hosts cannot recover `amountU256`, `ownerAuthSecret`, or `nullifierSecret` from `cm`, `nf`, `encryptedNoteCiphertext`, or `chronolog-stark-proof/v1`.
     * **Nullifier unlinkability (observational equivalence):** Observing `(cm_1, cm_2)` followed by spending one note (`nf`) is observationally indistinguishable as to which note was spent.
     * **Non-malleability & recipient binding:** Modifying `publicRecipientHash`, `publicWithdraw`, `logId`, or `assetId` without the owner secret breaks verification.
     * **Cross-log replay prevention:** A valid spend on `scopeLogId_A` cannot be replayed on `scopeLogId_B`.
3. **Gate 3 — Cross-Runtime Determinism & PQ Parity (`Node` + `Chromium` + `workerd`):**
   * Mirroring `pnpm test:pq-platforms`, run the exact compiled `chronolog-zk-verifier.wasm` binary across Node.js, real Chromium (Playwright), and Cloudflare `workerd` over a corpus of valid and adversarial fixtures for Circuits 1, 2, and 3.
   * Assert bit-for-bit identical return codes, identical `UsageVector` fuel consumption, and identical rejection codes across all three runtimes; fail the gate if any runtime is unavailable.
4. **Gate 4 — Supply-Chain & Float-Free Enforcement:**
   * `cargo-deny` confirms zero classical elliptic-curve / pairing / SNARK-wrapper dependencies.
   * `chronolog-wasm/v2` `'ledger-strict'` loader confirms zero `f32`/`f64` instructions in `chronolog-zk-verifier.wasm` and pinned SHA-256 match against `chronolog-wasm-manifest/v2`.

### 5.4 Mandatory Negative & Adversarial Test Vectors

Every implementation of `chronolog:zk` and Circuits 1–3 MUST pass the following deterministic negative test suite (both in unit tests and in the 3-runtime cross-platform harness):

| Test ID | Attack / Adversarial Vector | Expected Deterministic Result |
| :--- | :--- | :--- |
| **ZK-NEG-01** | Single bit flipped anywhere inside `proofBytes` (Merkle sibling, OOD eval, sumcheck coeff, or PoW nonce) | `zk:invalid_proof` (exact same fuel debited as valid proof) |
| **ZK-NEG-02** | Valid proof paired with 1-bit flip in `public_inputs_bytes` (e.g., `nextStateRoot`, `signedPower`, or `publicWithdraw`) | `zk:public_input_mismatch` |
| **ZK-NEG-03** | Valid proof replayed with swapped `vkRef` (different circuit or profile) | `zk:public_input_mismatch` |
| **ZK-NEG-04** | `chronolog-stark-vk/v1` specifying `BN254`, `BLS12-381`, `KZG`, `Groth16`, `koalabear-ext4`, or 8-element BabyBear Poseidon2 (`<256` bits) | `zk:unsupported_vk` |
| **ZK-NEG-05** | `chronolog-stark-vk/v1` with downgraded `queriesPerRound` or `powBits` below `securityProfile` 128-bit floor | `zk:unsupported_vk` |
| **ZK-NEG-06** | Proof exceeding `MAX_PROOF_BYTES` (512 KiB + 1 byte) or VK exceeding `MAX_VK_BYTES` (64 KiB + 1 byte) | `zk:invalid_proof` / `zk:unsupported_vk` (bounded pre-parse fuel) |
| **ZK-NEG-07** | **Circuit 1:** Duplicate validator signer included twice to inflate `signedPower` past 2/3 | Prover constraint failure; forged proof fails with `zk:invalid_proof` |
| **ZK-NEG-08** | **Circuit 1:** Non-ascending signer index order `[5, 3]` or swapped leaf intervals in recursive tree | Prover constraint failure; forged proof fails with `zk:invalid_proof` |
| **ZK-NEG-09** | **Circuit 1:** Boundary quorum failure `signedPower * 3 == totalPower * 2` (exact 2/3, not strict `> 2/3`) | Prover constraint failure; forged proof fails with `zk:invalid_proof` |
| **ZK-NEG-10** | **Circuit 1:** Valid ML-DSA-65 signature over wrong domain context (missing `"chronolog/ML-DSA-65/v1"` or wrong `logId`/`epoch`) | Prover constraint failure; forged proof fails with `zk:invalid_proof` |
| **ZK-NEG-11** | **Circuit 2:** L2 validity proof with tampered `forcedInclusionWatermark` or mismatched `daCommitment` against `$l2` anchor | `zk:public_input_mismatch` (anchor rejected, `$l2` state unchanged) |
| **ZK-NEG-12** | **Circuit 3:** Valid shielded proof replayed a second time (double-spend of same nullifier `nf`) | `zk:nullifier_spent` (checked via `chronolog-cas-map/v1`) |
| **ZK-NEG-13** | **Circuit 3:** Single shielded tx containing two identical nullifiers `[nf, nf]` | `zk:nullifier_spent` (and rejected in-circuit) |
| **ZK-NEG-14** | **Circuit 3:** `U256` modular overflow attack (`in_0 = 2^256 - 1`, `publicDeposit = 2`, attempting wrap to `1`) | Range/carry constraint failure; forged proof fails with `zk:invalid_proof` |
| **ZK-NEG-15** | **Circuit 3:** Front-running / malleability attack substituting `publicRecipientHash` on an in-flight unshield proof | `zk:public_input_mismatch` / `zk:invalid_proof` |
| **ZK-NEG-16** | **Circuit 3:** Note created on `scopeLogId_A` presented for unshielding on `scopeLogId_B` | `zk:invalid_proof` / `mesh:invalid_state_proof` |
| **ZK-NEG-17** | Invocation of `zk_verify` with remaining fuel $1$ unit below the deterministic cost formula | `vm:fuel_exhausted` (`FuelMeter.exhausted === true`) |
| **ZK-NEG-18** | Verifier WASM artifact containing an injected `f64.add` instruction | Rejected at load time with `wasm2:float_forbidden` |

---

## 6. Package Layout & Implementation Checklist

`chronolog-ledger` organizes the PQ ZK layer cleanly across Tier-1 verifier packages (portable to Node, browser, and `workerd`) and prover / formal-verification packages:

| Package / Crate | Runtime Tier | Responsibility |
| :--- | :---: | :--- |
| `crates/chronolog-zk-verifier` | **Tier 1 (`wasm32-unknown-unknown`, `no_std`)** | Pure-Rust, float-free WHIR + FRI STARK verifier (`babybear-ext5`, `koalabear-ext8`, `goldilocks-ext3`; `poseidon2-256`, `poseidon2-384`, `blake3`, `sha256`), canonical CBOR `chronolog-stark-vk/v1` & `chronolog-stark-proof/v1` parser, pinned SHA-256 manifest output. |
| `packages/zk-host` (`@chronolog-ledger/zk-host`) | **Tier 1 (TS + embedded pinned `.wasm`)** | Registers `chronolog:zk` (`zk_verify`, `zk_vk_info`) into upstream `WasmSandbox` (UP-1), implements two-phase deterministic `FuelMeter` debiting, CAS hydration of `vkRef`, and 3-runtime parity tests (`Node`/`Chromium`/`workerd`). |
| `crates/chronolog-zk-circuits` | Prover / Native / Client WASM | Plonky3 + WHIR prover implementations for Circuit 1 (`qc-mldsa65-agg` leaf + recursive aggregator + root) and Circuit 3 (`shielded-note-transfer` + client WebWorker prover build). |
| `crates/chronolog-l2-zkvm` | Prover (SP1 / OpenVM / Jolt pure-STARK) | Circuit 2 `riscv32im` guest batch executor (`CTIR` + `no_std` Rust L2 runtime) strictly in pure hash-based STARK/WHIR mode (zero Groth16/BN254). |
| `formal/lean/zk` | Formal Verification (Lean 4) | `clean` & `zkLean` formal specifications and soundness/completeness proofs for Circuits 1, 2 (precompiles), and 3, exporting `chronolog-proof-cert/v1` certificates for `$seals.specs` (`nanoda-lean4.wasm`). |
| `formal/crypto/shielded_notes.spthy` | Symbolic Verification (Tamarin/ProVerif) | Symbolic secrecy, nullifier unlinkability, non-malleability, and cross-log replay resistance models for `chronolog-shielded-note/v1`. |
