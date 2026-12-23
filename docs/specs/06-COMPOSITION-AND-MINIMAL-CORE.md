# 06 — Composition Across Sovereign Authorities, The Minimal Core & Roadmap

**Status:** Active foundational specification (Pass 5, 2026-12-22, on Chronolog 0.3.3).  
**Central Question:** *Under what conditions may one authority rely on another, how is a row of one ledger shown to another, what does the Minimal Core demonstration show, and what are the Phase 0–7 roadmap and the golden vector suite?*  
**Companion Specifications:** [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) · [`01-COMPUTATION-AND-EVIDENCE.md`](01-COMPUTATION-AND-EVIDENCE.md) · [`02-TEMPORAL-SEMANTICS.md`](02-TEMPORAL-SEMANTICS.md) · [`03-RESOURCES-AND-AUTHORITY.md`](03-RESOURCES-AND-AUTHORITY.md) · [`04-EXECUTABLE-TRANSITION-SEMANTICS.md`](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [`05-AUTHENTICATED-STATE-AND-WITNESSES.md`](05-AUTHENTICATED-STATE-AND-WITNESSES.md)  
**Upstream Foundations (Chronolog 0.3.3):** `docs/SHARING.md` · `docs/FINALITY.md` and `peer-session/src/log-anchors.ts` (anchor finality) · [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) · `chronolog/effects`

> **Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** this document owns `LedgerImport`, `ImportSource` and `importId` (§1.4), what a committee signs and how it is checked (`CommitteeMember`, `CommitteeConfig`, `ExecutionSignable`, `SettlementQC`, `committeeConfigHash`, `verifySettlementQC`; §2, `packages/core/src/committee.ts`), the Minimal Core demonstration (§3), the Phase 0–7 roadmap (§4), the 11 golden conformance vectors (§5) and the repository layout (§6).
>
> **Imported:** the domain record and `AnchorPolicy` from [Spec 00 §3](00-CHRONOLOG-REFACTORS.md); the ways to believe a state from [Spec 01](01-COMPUTATION-AND-EVIDENCE.md); objects, statements, intents, the kernel and the escrow module from [Spec 03](03-RESOURCES-AND-AUTHORITY.md); `CRL` and `chronolog-proof-cert/v2` from [Spec 04](04-EXECUTABLE-TRANSITION-SEMANTICS.md); the tables tree and its root from [Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md). `ProllyProof` (`chronolog-prolly-proof/v1`) and `verifyProllyProof` are Chronolog's, as are checkpoints.
>
> **Codec ([Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md)):** every canonical structure below is encoded with `encodeLedgerCbor` / `decodeLedgerCbor` and hashed per the preimage registry. No wire tag freezes until the Lean 4 and TypeScript reference evaluators pass the golden vectors (§5).

---

## 1. Composition Across Sovereign Authorities

**Status.** One ledger acts on another through **imports** (§1.4): an object, a balance or an absence, proven under a state that ledger's committee signed. The page-log reducer checks them, and `examples/bridge-demo` moves an asset between two page logs, back, through a change of the other's committee, and out once that one went silent. A reader outside every log checks the same thing with the same code, or runs the ledger's record itself ([Spec 01 §2](01-COMPUTATION-AND-EVIDENCE.md)). A contract that must not believe a committee has the steps shown ([Spec 07](07-DISPUTES.md)). What replaces the committee's extra signature is a point of the log, one for all its answers: [NATIVE.md §3](../NATIVE.md).

### 1.1 Why narrow, proven objects beat general foreign-state interpretation

Chronolog's verified sharing ([SHARING.md](file:///home/werg/chronolog/docs/SHARING.md)) rests on four principles:

1. **Receiver-selected verification:** a consumer verifies exact inputs, pinned code or a qualified proof; it never trusts a publisher to compute a result.
2. **Explicit coverage:** every shared claim binds the exact authenticated cut it was derived over; incomparable cuts surface as `reconciling`.
3. **Independent disclosure policy:** source governance controls what is disclosed; target governance decides what rights those facts confer.
4. **Provisional vs. settled truth:** computation correctness is orthogonal to whether unseen source facts may still arrive.

Letting reducers in log `B` read or interpret arbitrary state of log `A` is the wrong abstraction:

| Failure mode of general foreign-state interpretation | One proven object |
| :--- | :--- |
| **Execution-engine coupling:** `B` must host `A`'s reducer runtime, fuel rules and schema versions. | `B` checks signatures over a state and a Chronolog prolly proof of one entry under its tables root. No foreign reducer runs. |
| **Witness and disclosure bloat:** a foreign query can disclose whole histories. | One self-contained statement with an inclusion proof for one table entry. |
| **Prefix-stability violation:** ambient foreign observations change after the consumer settles. | Foreign state enters only as explicit input bytes of a fact. |
| **Blurred authority:** implicit reads hide whose governance and recovery rules the consumer trusted. | Each contract's terms name the committee it believes (§1.4); a program outside brings its own pins. |

*§1.2 and §1.3 described `CertifiedExport`. It is gone: [Spec 01 §4](01-COMPUTATION-AND-EVIDENCE.md) says what does each thing it could.*

### 1.4 Imports: acting on another ledger's state

```ts
interface LedgerImport {                    // carried by the fact, in the payload's `imports`
  attestation: ExecutionSignable            // the state a committee signed: log, domain, cut, tables root (§2)
  certificate: SettlementQC                 // `execution` kind, more than two thirds of the committee's weight
  committee: CommitteeConfig                // the committee itself: every member's key and weight
  row:                                      // what the state shows
    | { kind: 'object'; object: VersionedObject }                               // an object, whole
    | { kind: 'account'; principalId: Bytes32; resourceId: Bytes32; balance: U256 }
    | { kind: 'unused'; actor: Bytes32; importId: Bytes32 }                     // nobody there used that import for that actor
  proof: Uint8Array                         // Chronolog's prolly proof of the row's entry under that root, or of its absence
}
interface ImportSource { logId: Bytes32; domainId: string; committeeConfigHash: Bytes32 }
```

* **Identity.** `importId` hashes the source ledger and the name of the row: an object at one version, an account as of `executedThroughMs`, or an unused import. Which signatures, committee or path prove it makes no difference. An intent names it in `readOnlyRefs` as `{kind: 'import', importId, target}`, so signers agree to the row and to who acts on it, and not to who carries the proof.
* **Check** (`checkImport`, Spec 03 stage 3b), synchronous in the reducer: the certificate verifies for the committee the import carries (`qc:*`), and the row is an entry of the attested root, or missing from it (`import:not_in_state`).
* **Whom to believe is the contract's choice.** Anyone can form a committee and sign with it, so the kernel judges only that the committee it was shown did sign. The predicate sees the committee's hash and compares it with the one its own terms name. A contract may instead go by `configured`: the ledger binding's signed config lists ledgers with their committees (`LedgerProgramConfig.sources`), which is a Chronolog authority act and admits nothing by itself. A predicate that asks neither believes anybody.
* **Whose it is.** `target` names the predicate run that acts on the import: that of a consumed object, of a withdrawal from an object's account, or of a mint or burn. Its **actor** is the object, the owner of that account, or the resource. An import no predicate acts on is refused (`import:bad_target`), and so is one for an output: every new object would be someone new.
* **Once for each actor.** The `imports` table records `actor ‖ importId → {txId, atMs, sourceLogId, sourceDomainId}`, and a second use by the same actor is `import:already_used`. An import becomes used only when its actor's own predicate accepted, so nobody can spoil what is meant for someone else, and two contracts can act on one fact independently. A predicate must refuse an import for it that it does nothing with.
* **What a predicate sees** (`CtxImports`, Spec 04 §2.4): the row, the source, the committee, the state's root and cut, and the target.

**Trust.** A contract believes the committee it names, whose members sign only what they folded themselves (`finalState`), and the source log's authority, including its genesis and any later rebind. Nothing is replayed: members with more than two thirds of the weight can sign a false state, and the contract will act on it. A contract that must not rely on that has the steps shown instead ([Spec 07](07-DISPUTES.md)). The damage ends at the contracts that name that committee. The same members can order two histories of a `settled-sequence` ledger (Spec 00 §3.4), and then sign a true state of each. The attestation carries the source binding's program hash (`contractHash`) for a reader, but predicates do not see it, because two ledgers that name each other could then never both be bound. A source that wants to be relied on seals its binding.

**The committee's part** is `packages/runtime/src/attest.ts`: `finalState` derives the attestation from a member's own final fold, `signAttestation` signs it, `certifyState` collects signatures. `proveObject`, `proveBalance` and `proveRow` open the state. Members need no protocol among themselves: at one final cut they derive the same bytes. Their signatures and proofs may travel by any path.

**Vaults** (`packages/kit/src/bridge.ts`) are a module over this and nothing more. They let an asset of one ledger be used on another, such as a public ledger's money on a private one (an L2). These are *signed* vaults, which trust the other ledger's committee; [Spec 07 §1](07-DISPUTES.md) says when to choose one that does not.

* **In.** A vault object at home keeps deposits in its account. Its terms hold a limit and what it knows of the other ledger (`Peer`): its log and domain, the committee it believes, how many handovers led to that one, and the state the last one named (`base`). A deposit leaves a message object saying how much and for whom; importing that away mints as much of a claim for exactly that person (`predicate-controlled` supply, Spec 03 §1.2). The other ledger keeps the same record about home, as one object of its genesis whose id the claim's policy names. Nobody can make a second one, which would still believe a committee that had handed over.
* **Out.** Burning claims leaves a message away that pays out of the vault at home. Deposits and payouts only read the vault, so any number go on at the same time. The guard judges each message when it is made: at home the vault grew by its amount in the same transition, and by nothing that another contract owed it; away that amount was burned. Claims and messages under way thus never exceed what the vault holds, as long as both committees are honest. A false committee can take what is in the vaults that trust it, up to their limits, and nothing else.
* **Without the other ledger.** When it goes silent, whoever holds a claim there starts closing the vault with the last signed state they know; if no state was ever signed, a depositor starts it. For `waitMs` anyone may show a later state. One from after closing began opens the vault again; otherwise the latest shown is final. Then claims in that state, the exits it holds and deposits it had not minted are paid from the vault, each against a proof, with nobody's cooperation.
* **Another committee.** A ledger's committee can change while vaults and claims stay where they are.
  1. The committee that leaves signs so (`signHandover`): a statement for the ledger the contract is on. It names the contract, how many handovers that has followed, the committee that signs, member by member with its weights, the last state it stands by, and the committee that follows.
  2. Anyone carries it there (`followHandover`). The guard recomputes the hash of the committee it believes from the list, and counts the weight of those who signed. It takes more than two thirds, the same as for a state.
  * Nothing else will do. No role on either log, no owner and no single key can hand over, nor can the next committee by itself. The other ledger's log has no say in it.
  * The state it names must not be from the future, by the clock of the ledger the contract is on. One wrong number there, such as microseconds for milliseconds, and nothing the next committee signs would count until that time. The same holds for a state shown while a vault closes, or to start that. A state that is a moment ahead is taken a moment later.
  * One statement is good for one contract, once. Each vault and each peer has its own.
  * A member signs one handover for each contract and number. Of two that were both signed, whoever carries one first decides.
  * A committee has 58 members at most, as many as fit in one statement. A larger one could never hand over, so it is refused where it is made (`committeeOf`), when it signs, and wherever its signatures are checked (`qc:too_many_members`). A ledger may have more members than that: then some of them sign its states.
* **What the old committee's word is worth then.** Only the state its handover names. The vault keeps that state's root and time as `base`, and otherwise believes the new committee, about later states. So leaked keys of the old one prove nothing: no exit, no later state while closing, no second handover. A handover that was passed over cannot be used later, even if the same committee returns, because its number has passed.
  * An exit the old committee had proven but nobody had carried is proven again, from `base` or by the new committee. Its `importId` names the message and not who proved it, so it is still paid once.
  * While a vault is closing, a handover also shows its state. That state must be the one shown last or a later one. If it is from after closing began, the vault opens; otherwise closing goes on, and the new committee has the rest of the time to show it is alive.
  * If the new committee never signs, `base` is a state everyone can start closing with, a depositor too. The way out then works as if the ledger had stopped there.
  * Once a vault has noted a state, a proof from exactly that state counts whoever signed it, since its root fixes all that is in it.
  * When the same committee also **orders** the ledger (Spec 00 §3.4), the operator goes in this order:
    1. Have the old committee sign a last state. From here on it signs no other.
    2. Have its members sign the handover for every vault and peer that knows the ledger, each naming that state.
    3. Carry them all at once (`followHandover`).
    4. Give the new members replicas and seats, then name them in a `domain_finality` for the ledger domain. The old members run on until a batch has settled under an authority cut past that act.
    5. From then on the new members order the ledger and sign its states. A proof made by the old ones is refused at the vaults (`predicate:rejected`), so leaked keys are worth nothing there; keep them safe until every vault has followed.

    `packages/runtime/src/ordered-bridge.test.ts` runs these steps. **Do not change who makes the authority domain final on Chronolog up to 0.3.3: the log would never be final again** (Spec 00 §5.1, ask 2). Until 0.4.0 the old members keep signing the authority domain, or it is final by a key that stays.
  * Until a handover is carried, a vault believes the old committee. So carry it at once, and keep the old keys safe until every vault has it.
* **A committee that has lost its keys cannot hand over**, once a third of the weight or more is gone. Nobody can do it for them. A way around the signatures would be a way for somebody to take the vault.
  * What is left is the way out. A signed vault closes by the last state the committee signed later than `base`, if anyone kept it, and otherwise by `base` itself. So keep the last signed state, not only the exits. Deposits the final state had not minted go back to whoever made them.
  * If nothing was signed since the vault was opened or handed over, whatever happened on the other ledger since then is lost to the vault.
  * *With steps this ends* (design, next item): a vault then believes whoever may make a step, and not the committee alone.
* **Once the other log changes its orderers by steps** ([09-LEAST-WORK.md](09-LEAST-WORK.md) §4; Chronolog's `docs/ORDER_RECOVERY.md`; design, not built), the vault keeps the last step it was shown and goes over to another by the same rule as a device. The handover signed by the old committee then goes. A claim rests on a batch, and these are its rules (`formal/tla/ClaimWaits.tla`):
  1. **The paying log counts by the dates of its own batches** since when it has held that batch, and never by the other log's dates. Whoever has a stolen ordering key can date a batch hours before it was made. The claim waits for as long as the vault says.
  2. *A step that changes who orders begins the wait anew.* One that keeps the orderer changes nothing.
  3. *But only a step that is shown within the other log's waiting time,* 7 days by default, as its list had it when the vault was opened. So a claim is settled after that time and one wait at the latest. Otherwise an owner could hold it up for ever by naming another orderer every few days.
  4. *The claim ends if somebody shows that the batch isn't in:* by a chain under the last step taken that has another batch in that place, or by a stronger step in place of the one the batch was made under. It can be made anew once the entry is in the chain again.
  5. *A new claim is shown under the last step the vault has taken.*
  6. *Somebody has to look at the claims,* and the wait has to be longer than they need. A branch that a thief shows only to the paying log is seen by nobody else.
  * **What stays open:** a claim can't be safer than the entry it rests on. If the other log goes silent, a claim already made is paid if nobody shows another chain. If it is stopped by two batches for one place, new claims wait for its next step.
* **What that asks for.** Someone who keeps the last signed state has to look at home once every `waitMs`, or an outdated one can win. Claims held by contracts away cannot be taken out this way. The way out is for a ledger that stopped: a committee that goes on signing can keep opening the vault while it leaves someone's exit out.

Lean proves the kernel's part (`imports_attested`, `import_judged`, `import_used_once`, `withdrawals_authorize`, `predicate_decides_supply`; Spec 03 §6.3). For the module it proves what its guard guarantees, about the very program the kit ships (`VaultProofs.lean`, listed in Spec 03 §6.3; `conformance/golden-vectors.test.ts` compares the program):

* A payout rests on a certified exit from a state the vault believes, or, once closing has run out, on the final state. Nothing is paid for twice, and nothing beyond what the vault's account holds is paid.
* Nobody ever gets an allowance over a vault's accounts, since the guard refuses every grant in its name. So nothing leaves them in another way.
* A deposit is announced once, for what was paid in, within the limit.
* While a vault closes, only a later state replaces the one shown, or a handover names the same one. Once closing has run out, nothing changes the vault.
* Whom a vault or a peer believes changes only by a handover for it, signed with their keys by members of more than two thirds of the weight of the committee it believed. Each counts once, in its turn. Every peer descends from one in the genesis, every vault from one there or from an opening.

The proofs do not cover the policy that mints the claim on the other ledger. The predicates run alike in Lean, TypeScript and the pinned interpreter (`conformance/kit-parity.test.ts`).

**What one person can do alone** with a vault, by what they hold. Each was tried as an attack on the signed vault (`bridge.test.ts`) and the checked one (`checked.test.ts`), unless it says otherwise.

| Who | Can | Cannot |
|---|---|---|
| One member of the other ledger's committee, or as many as hold two thirds or less | Nothing | Sign a state or a handover: not with their weight written larger, their name listed twice, others left out, or signatures from another vault, number or ledger |
| Any role on either log, an administrator's too | Nothing | Hand over. No guard here asks for a role |
| A member of the next committee | Nothing before it is handed over | Hand over to themselves |
| Whoever opened a vault | Say once where a checked vault begins, which depositors compare (Spec 07 §6) | Begin it again, or change anything |
| Whoever issued the asset, or made the claim's policy | Nothing | Pay out, mint claims nobody paid for |
| Whoever makes an object that looks like a peer, a vault or a message | Nothing | Have it believed: only what the guard judged when it was made counts, and peers come from the genesis alone |
| Whoever writes the list of sources in home's binding | Say which committees contracts of their own should go by | Have a vault or peer believe one |
| Whoever alone holds the key of a `gate` (Spec 07 §9) | Keep back every question, so that a false post stands. So every member has to have it | Take anything without a committee that signs the false state |
| The owner of a ledger without voters | Bind its program anew, on either side. Away: write a state that says what they like, which an honest committee then signs, and empty a *signed* vault. At home: replace the guards | Have a *checked* vault go by other rules than it was opened with (Spec 07 §8). *Under voters nobody can do this alone (`voters.test.ts`)* |
| Whoever may revoke keys at home | Keep someone's transactions out | Take what is theirs. *By the kernel (`auth:revoked`), not tried here* |
| Whoever may write many rows to a ledger that can be checked | Fill the tree around somebody's rows, so that a step that touches them is too large for it: about 3,600 rows hold up an exit asked for at home, about 1,000 hold up that ledger's following a new committee of home's. *Estimated, not tried; open, Spec 07 §7.2* | Take anything, or hold up a signed vault's exits |
| One orderer, or one who ends the ledger domain away | Stop it, or leave somebody out | Keep anyone from the way out. An exit that never got into a signed state needs a request at home, and a checked vault (Spec 07 §5) |

### 1.5 Taxonomy of cross-authority trust relationships

Shared codecs do not collapse distinct trust architectures. Every integration states which relationship applies across the four boundaries (governance, execution, agreement, disclosure):

| Relationship | Ultimate settlement authority | Boundaries | Data availability | Economic recognition |
| :--- | :--- | :--- | :--- | :--- |
| **Sovereign Peer** | The peer's own governance and declared finality. | All four independent of the consumer. | The consumer needs the import, and nothing of the history. | Each contract names the peer's committee in its terms, and acts on an import once (§1.4). |
| **Rollup** *(Phase 7)* | Parent-enforced validity, ordering and settlement. | Child constrained by the parent's verifier; the parent enforces exit. | Complete child batch data on the parent. | A checkpoint on a parent is only an anchor; rollup status needs parent-enforced validity and unilateral exit. |
| **Validium** *(Phase 7)* | Parent-enforced validity plus external DA. | Parent enforces validity proofs; DA and disclosure stay off-parent. | External DA committee or local possession. | Says openly whom one relies on for the data. |
| **Private Side Log** | The side log's encrypted authority and key-group model. | Confidentiality boundary (encrypted key-group domains). | Group members retain private history, and the last signed state for the way out. | Holds public money through a vault on the public ledger; discloses only the rows it proves (§1.4). |
| **Application / Audit Fork** | Successor genesis governance (`FORKS.md`). | Shared ancestry up to the fork cut. | The fork origin pins the source history manifest. | **No automatic recognition** ([Spec 03 §4.4](03-RESOURCES-AND-AUTHORITY.md)). |
| **Recognized Economic Authority** | Issuance / redemption / migration authority pinned in resource policy ([Spec 03 §4.2](03-RESOURCES-AND-AUTHORITY.md)). | Separates resource identity, issuance and redemption authority. | Verifiable lineage to recognized issuance or migration. | Moves only through an explicit migration directive (Phase 4 design, [Spec 03 §4.3](03-RESOURCES-AND-AUTHORITY.md); no code). |
| **Replica** | Same log, same pinned rules, same domain records. | Identical. | The whole history, or a checkpoint and what came after it. | Not composition: independent verification of the same authority. |

---

## 2. What a Committee Signs: the `SettlementQC`

A domain names its finality verifier in its domain record (Spec 00 §3.1). `bft-qc` is one kind: a fixed, weighted ML-DSA-65 committee signs QCs. On the `settled-sequence` lane Chronolog runs it: members agree on batches and certify them, and those certificates make the domain final (Spec 00 §3.4). The `SettlementQC` of this section is another thing, the ledger's own: it says which **state** the members folded. It is **offline evidence only**: it never feeds its domain's fold or decides its finality. A committee that produces QCs is an untrusted evidence producer; the pinned verifier checks them. There is no settlement RPC, and no ordinary flow waits for a QC.

### 2.1 The committee, and what it signs

The `signerBitmap` lives only in `SettlementQC`, never in a signed body, so the signed hash does not depend on which quorum signed.

```ts
export interface CommitteeMember {
  readonly principalId: Bytes32     // principalId(pubKey); strictly ascending, unique
  readonly pubKey: Uint8Array       // ML-DSA-65 public key, 1,952 bytes
  readonly weight: U64              // 1 .. 2^64 - 1
}

export interface CommitteeConfig {
  readonly members: readonly CommitteeMember[] // non-empty
}
```

`committeeConfigHash = SHA-256(encodeLedgerCbor({"chronolog-ledger/committee/v2": [{id: principalId, weight}, …]}))`, in the committee's order. The keys are not in it, since a `principalId` is the hash of its key; so a contract can compute it from ids and weights (§1.4). `validateCommitteeConfig` refuses more than 58 members (`qc:too_many_members`), an empty roster, extra keys, a wrong key length, a `principalId` that is not the hash of `pubKey`, unsorted or duplicate members, or a weight outside `1 .. 2^64 − 1` (`qc:invalid_config`), and a total weight above `2^64 − 1` (`qc:weight_overflow`).

Every signature is ML-DSA-65 (FIPS 204), checked with `verifyMLDSA65Sync` unless the context supplies `verifySignature`, over 32 bytes that stand for:

```ts
export interface ExecutionSignable {       // the state its members folded over a final cut
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly executedThroughMs: U64
  readonly executedInputFrontierHash: Bytes32
  readonly executionFrontierHash: Bytes32
  readonly domainStateRoot: Bytes32         // the tables root of the folded ledger state
}
```

```text
executionAttestationPreimage = SHA-256("chronolog-ledger/qc-exec/v2"   ‖ encodeLedgerCbor(ExecutionSignable))
```

How the fields are filled (`finalState`): `contractHash` is the ledger binding's `programHash`, `executedThroughMs` the final cut, `executedInputFrontierHash` the cut hash (`chronolog-ledger/page-log-cut/v1` over the log, domain, cut time and accepted facts) or, on the `settled-sequence` lane, the last batch's digest, which commits to every batch before it, with that batch's time as `executedThroughMs`; `executionFrontierHash` Chronolog's checkpoint state root, and `domainStateRoot` the tables root of the final ledger state.

### 2.2 `SettlementQC` and `verifySettlementQC`

```ts
export interface SettlementQC {
  readonly format: 'chronolog-settlement-qc/v1'
  readonly qcKind: 'execution'
  readonly committeeConfigHash: Bytes32
  /** LSB-first: member i is byte (i >> 3), bit (i & 7); length ceil(n / 8). */
  readonly signerBitmap: Uint8Array
  /** One ML-DSA-65 signature (3,309 bytes) per set bit, in ascending member order. */
  readonly signatures: readonly Uint8Array[]
}
```

`verifySettlementQC(signable, qc, committee, ctx)` with `ctx: QCContext = {logId, domainId, contractHash, throughMs, verifySignature?}` returns `{ok: true, signedWeight, totalWeight, indices}` or the first failure:

1. **Committee and format:** `validateCommitteeConfig` (`qc:invalid_config`, `qc:too_many_members`, `qc:weight_overflow`); `qc.format` (`qc:invalid_config`).
2. **Context:** the signable has no `signerBitmap`; `qc.qcKind` is `execution`; `logId`, `domainId`, `contractHash` and `executedThroughMs` equal the context; `qc.committeeConfigHash` and `signable.committeeConfigHash` equal `committeeConfigHash(committee)`. Otherwise `qc:context_mismatch`.
3. **Bitmap:** length `ceil(n / 8)` (`qc:bitmap_length`); bits `j >= n` zero (`qc:nonzero_bitmap_padding`).
4. **Count and length:** one signature per set bit (`qc:sig_count_mismatch`), each 3,309 bytes (`qc:invalid_sig_length`).
5. **Weight:** `signedWeight * 3 > totalWeight * 2` in exact `bigint` arithmetic (total at most `2^64 − 1`); otherwise `qc:insufficient_weight`.
6. **Signatures:** the signable's fields must be 32-byte digests and `u64` values (`qc:context_mismatch`); every set member's signature must verify over the preimage (`qc:invalid_signature`).

`decodeSettlementQC` reads the strict CBOR and nothing else (`qc:malformed` where a caller names it). Which entries are final is not this certificate's business: that say the domain's anchors or batch certificates (Spec 00 §3).

### 2.3 The `[4, 1, 1, 1]` vector and fault models

`verifySettlementQC` must pass this asymmetric vector. The threshold is proved for it in Lean (`weighted_quorum_4111`, `WeightedQuorum.lean`), the golden vector suite checks it against the Lean oracle (`crl-oracle weighted-qc`), and `examples/committee-demo` runs it end to end. `decideDomain` under `committeePolicy` and Chronolog's `bftPolicy` count alike (`ordered-committee.test.ts`); the padding row applies only to the QC verifier.

| Committee weights | `totalWeight` | Signer subset | `signedWeight` | `3 * signedWeight > 14`? | Required result |
| :--- | ---: | :--- | ---: | :--- | :--- |
| `[4n, 1n, 1n, 1n]` | `7n` | `{1, 2, 3}` | `3n` | `9 > 14` (false) | **Reject (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0}` | `4n` | `12 > 14` (false) | **Reject (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0, 1}` | `5n` | `15 > 14` (true) | **Accept** |
| `[4n, 1n, 1n, 1n]` | `7n` | `{0, 1}` with pad bit set (`0x13`) | `5n` | — | **Reject (`qc:nonzero_bitmap_padding`)** |

Always more than two thirds, also for a ledger ordered by a crash-tolerant committee or by one orderer (`sequenceCommittee`): most of a committee of three can order its ledger, but all three must sign a state.

### 2.4 Signature bytes, PQ posture and proofs

#### Signature-byte arithmetic (not measured transport frames)

An ML-DSA-65 signature is **3,309 bytes** (3,312 as a CBOR `bstr`). The signature payload of an equal-weight quorum of $k = \lfloor 2n/3 \rfloor + 1$ signers is $3{,}312 \times k + \lceil n/8 \rceil$ bytes:

| Validators (`n`) | Faults (`f`) | Quorum (`k`) | Signature bytes (`k * 3,312 + ⌈n/8⌉`) |
| ---: | ---: | ---: | ---: |
| **4** *(Minimal Core)* | 1 | 3 | 9,937 B (~9.7 KiB) |
| **7** | 2 | 5 | 16,561 B (~16.2 KiB) |
| **13** | 4 | 9 | 29,810 B (~29.1 KiB) |
| 16 | 5 | 11 | 36,434 B (~35.6 KiB) |
| 64 | 21 | 43 | 142,424 B (~139.1 KiB) |
| 128 | 42 | 86 | 284,848 B (~278.2 KiB) |
| 256 | 85 | 171 | 566,384 B (~553.1 KiB) |

Under an anchor policy each signer instead adds one 3,309-byte signature per anchor statement, and one statement covers up to `MAX_ANCHOR_COVERS = 4096` facts. **Phase 4 benchmark requirement:** before closing Phase 4, measure end-to-end bytes (facts, deciding anchor statements, peer framing), ML-DSA-65 anchor verification time on Node.js, Chromium and `workerd`, and storage growth over 10,000 final-cut advances.

#### Post-quantum posture

| Role | Phases 0–4 baseline | Phase 5+ |
| :--- | :--- | :--- |
| Long-lived identities and authority | ML-DSA-65 (FIPS 204), 32-byte `principalId` | Kept |
| User `TransitionIntent` auth | ML-DSA-65 | Kept; optional client-side zk |
| Finality signers (notary, owners or committee) | ML-DSA-65 per hash-chained anchor statement (`chronolog/anchor/v1`); `bft-qc` evidence: `SettlementQC` | Optional periodic compressed checkpoints |
| Checkpoints and rows shown elsewhere | Running the record, Chronolog checkpoints (`chronolog-checkpoint/v4`), a committee's `SettlementQC` | A validity proof |
| Confidentiality / private domains | ML-KEM-768 (FIPS 203) + `hkdf-aes-256-gcm` (key-tagged TreeKEM) | Kept |
| Proof-system commitments | Not on the value-bearing critical path | Further backends qualified in Phase 5 |

Chronolog ships a qualified transparent STARK reference pipeline in [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) ([`proofs/sequence/qualification.json`](file:///home/werg/chronolog/proofs/sequence/qualification.json)):

| Recorded metric (`proofs/sequence/qualification.json`) | Upstream baseline |
| :--- | ---: |
| Authentication receipt size | 223,765 B (~218.5 KiB) |
| Projection receipt size | 224,537 B (~219.3 KiB) |
| Warm Node.js verification | 302 ms |
| Warm Chromium verification | 126 ms |
| Warm Cloudflare `workerd` verification | 90 ms |
| Cold Cloudflare `workerd` verification | 239 ms |

A `proofs/sequence/` receipt proves a sequence projection relation. It is not a compressed quorum certificate, and this specification makes no QC-versus-STARK performance claim.

#### Where proofs belong

A proof system is a verifier in Chronolog: an entry of the kind `proof` in the log's registry. The ledger has no registry of its own. Which statements get a proof, and how the state is laid out so that most of them need only a short path, is Chronolog's `docs/PROOFS_BY_DESIGN.md`.

#### Admission gate for Phase 5 proof backends

1. **No silent security promotion:** [`proofs/common/README.md:25`](file:///home/werg/chronolog/proofs/common/README.md#L25) documents a soundness target below ML-DSA-65's security category. `securityProfile` and `soundnessModel` record it as is and never promote it to 128-bit PQ.
2. **Reviewed QROM + BHT argument before value movement:** before a transparent STARK/IOP backend (Plonky3, WHIR, or a bounded `CRL` transition prover) may authorize value movement or cross-authority settlement, it needs an independently reviewed concrete security analysis for one fixed parameter set, separating:
   * interactive IOP soundness error,
   * classical non-interactive Fiat–Shamir soundness,
   * **Quantum Random Oracle Model (QROM)** Fiat–Shamir soundness,
   * **Brassard–Høyer–Tapp (BHT)** quantum collision bounds on hash commitments ($O(2^{n/3})$ quantum vs. $O(2^{n/2})$ classical),
   * knowledge soundness, recursive composition error, and (if witnesses are shielded) zero-knowledge hiding.

---

## 3. The Minimal Core Demonstration

The Minimal Core is `examples/escrow-demo` and `examples/committee-demo`: a purchase escrow on one hostless Chronolog page log, with no blockchain machinery beyond Chronolog's own primitives.

### 3.1 Scope

| In the demos | Not in the demos, or elsewhere |
| :--- | :--- |
| One hostless page log; Alice (buyer) and Bob (seller) each run a replica (`LedgerSession`) and sync peer to peer (`reconcilePeerSessions`). No host stores, relays, orders or finalizes anything. | Economic PoS, staking, inflation, slashing; fee markets, storage rent |
| Two authored-order domains: `collab`, a plain pinned JS document topic (`DOCUMENT_SOURCE`: `append`, `set`), and `ledger`, holding the ledger program (`ledger` topic) and `chronolog/effects` (`effects` topic). | Cross-log bridges and Mainnet configuration |
| Finality by anchors, with `slackMs: 1000`: by default the owners, `committeePolicy([alice, bob], 'all')`; a notary option, `notaryPolicy(key)`; in the committee demo, `committeePolicy(members, 'majority')` for `ledger` only. | Unique units, delegated capabilities and allowances, which the kernel has but the demos do not show |
| The owner states and seals both domains' records and the CRL registry entry in the authority domain right after genesis (`LedgerSession.declare`); every replica refuses to follow a domain its records do not state as the genesis does. | An offline reader who replays: `replayRecord` in the committee demo's test |
| One fungible test resource and the kit's escrow (`Lock \| Release \| Refund`), whose effect `chronolog/effects` releases in the same fact. | A mixed-evidence UI (`createLiveView`, `evidenceForDomain`: Chronolog `CR-5`, not on main) |
| Carol's offline check of a weighted certificate over the final state (committee demo). | |

### 3.2 Sequence

```mermaid
sequenceDiagram
    participant Alice as "Alice (replica)"
    participant Bob as "Bob (replica)"
    participant Signers as "Anchor signers (owners, notary or committee members)"
    participant Carol as "Carol (offline reader)"

    Note over Alice,Bob: 1. Drafting in collab, concurrently, then sync
    Alice->>Alice: append "Purchase one desk for 100 TEST_USD." (authorTime 110)
    Bob->>Bob: append "Delivery included." (authorTime 120)
    Alice->>Bob: reconcilePeerSessions: both hold the same document
    Alice->>Bob: both sign the agreement (documentDigest of the merged text)

    Note over Alice,Bob: 2. Lock the escrow at 200, provisional at once
    Note over Alice,Bob: 3. Late edit by Bob at 230: document changes, ledger state does not
    Note over Alice,Bob: 4. Release at 300 (or Refund at 500): one fact, transition + effects release
    Signers->>Signers: publishAnchors rounds; windows close after slackMs
    Note over Alice,Bob: 5. status final on every replica; finalRelease returns the release
    Signers-->>Carol: committee demo: anchors, checkpoint, ExecutionSignable, SettlementQC
    Carol->>Carol: verifyAttestedState: decideAnchorFinality, checkpoint root, tables root, verifySettlementQC
```

### 3.3 Step by step

#### Step 1 — Drafting and the signed agreement

`openPurchase` builds the log with `createLedgerLog` (Alice creator and owner, Bob admitted as writer), opens the replicas, binds the ledger and effects programs (`LedgerSession.bind`) and the document topic. In `draftAgreement`, Alice appends a paragraph at 110 and Bob one at 120, each on their own replica; each first sees only their own draft; after sync both hold the same document in Chronolog's authored order. The agreement signs `documentDigest = SHA-256(utf8(paragraph texts joined by '\n'))`:

The agreement is a signed statement of the escrow module (Spec 03 §2.1, §2.4): the terms, no arbiter, 100 `TEST_USD`, deadline 500, and that digest, for this log and domain. Both parties sign the statement's digest. Later edits to `collab` cannot change it.

#### Step 2 — Locking

`fund` submits the lock from Alice's replica at author time 200 (`commandId: 'fund-1'`); the fact carries the agreement and the intent names it. The kernel's six stages (Spec 03 §2.2) run, and in stage 5 the escrow predicate checks the lock against the agreement. The escrow is a `sharedByPredicate` object; the outcome is provisional at once.

#### Step 3 — A late document edit

Bob appends a paragraph at 230. The document digest changes; the ledger state Alice reads (`alice.read()`) stays byte-for-byte the same JSON, tables root included. Escrow state depends only on ledger facts (`transition_stays_home` in Lean; `MixedDomainIsolation.tla`).

#### Step 4 — Release or Refund

`settleEscrowed` submits `Release` at 300 (before the deadline, Alice signs) or `Refund` at 500 (from the deadline on). The transition writes one effect intention, topic `ledger.consumed`, whose payload names the escrow and the outputs allocated to it, from which `paidTo` reads who was paid; the same fact carries the matching `effects` release (Spec 00 §3.2). Right after submit: `status` is `provisional`, `provisionalRelease` returns the release, `finalRelease` returns `null`.

#### Step 5 — Finality

`settle` runs anchor rounds (`publishAnchors`, then past `slackMs`, then again) and syncs. Every replica then reports `final`; `finalRelease` returns the release; `readFinal` returns the final ledger state; Alice's and Bob's states are equal. The tests (`escrow-demo.test.ts`) also cover: provisional while one owner has not anchored; release only before and refund only from the deadline; a double spend refused sequentially and, concurrently on two replicas, converging on the earlier spend; the notary policy; a fresh replica from an owner-signed checkpoint, refusing one signed by a writer; every declaration refusal of Spec 00 §3.2; document merge and a refused edit of a missing paragraph.

#### Step 6 — Carol, offline

**Why finality evidence, a program theorem and a state proof are not enough.** Finality evidence for the inputs, a Lean theorem for the escrow and an inclusion proof against a claimed root `R_2` do not establish that executing those inputs produced `R_2`: a prover can pair valid finality evidence with a proof against an unrelated root `R_fake`. So the certificate names the state's root, and `GV-18` (§5) checks that signatures over one state say nothing of another. Carol needs either her own replay or an execution QC she explicitly accepts.

* **Option A — she runs it herself.** She takes the ledger's record and the log's id (`replayRecord`) and comes to the final state on her own. The committee demo's test does it, and compares the result with what the members signed.
* **Option B — she takes the committee's word, `examples/committee-demo`.** The committee members are the `ledger` domain's anchor signers (`committeePolicy(members, 'majority')`; the anchor quorum counts members, since weighted anchors are `CR-7`). After the cut is final, each member derives an `ExecutionSignable` from its own replica (`finalState`: final checkpoint, `readFinal`, `decideAnchorFinality` over its anchor statements; fields as in §2.1). Members whose signable matches sign `executionAttestationPreimage` until more than two thirds of the weight has signed; `certifyState` builds the QC. Carol's `verifyAttestedState(evidence, pins)` checks the subject (`evidence:subject_mismatch`), re-decides the cut (`anchor:*`, `evidence:cut_mismatch`), decodes the checkpoint and checks it is that cut's fold with the signed state root (`evidence:checkpoint_invalid`, `evidence:checkpoint_mismatch`), checks that the signed `domainStateRoot` is the tables root of the checkpoint's ledger state (`evidence:state_invalid`, `evidence:state_mismatch`), and verifies the QC (`qc:malformed`, then `verifySettlementQC`). She then reads the settlement's intention under that tables root, from the tree nodes in the evidence (`recordReads`, `witnessTables`; `evidence:nodes_missing`). The demo runs with equal weights (3 of 4 sign) and with `[4, 1, 1, 1]` (weight 5 of 7).

#### Verifier artifact tiers

No offline bundle size is claimed before Phase 3–4 measurement. Benchmarks separate three tiers:

| Tier | Contents | Installed | Reference |
| :--- | :--- | :--- | :--- |
| **1. Verifier runtime** | `crl-interpreter.wasm`, extended `nanoda-lean4.wasm` (Phase 3), the Tier-1 JS verifier (`encodeLedgerCbor`, Chronolog's `verifyProllyProof`, `verifyMLDSA65Sync`, `decideAnchorFinality`, `verifySettlementQC`) | Once per app, browser or Worker | Phase 3 cross-runtime CI |
| **2. Program packages** | The escrow's CRL program and, from Phase 3, the Lean export package of its `chronolog-proof-cert/v2` | Once per deployed program | Upstream fixtures (not a lower bound for CRL): `C/specs/lean/ledger-v1.export` 1,234,093 B, `ledger-v2.export` 1,234,099 B, `chronolog-core.export` 2,343,374 B |
| **3. Per-settlement evidence** | Option A: final facts and anchor statements; Option B: anchor statements, the checkpoint, the signable and the QC; a single row: one prolly proof | Per verified settlement | One 3,309-byte signature per anchor statement; QC floor for `n = 4`, `k = 3`: 9,937 B; the committee demo reports QC, checkpoint and anchor counts without asserting them |

---

## 4. Evidence-Gated Phase 0–7 Roadmap, Formal Milestones and Deferred Non-Goals

### 4.1 Roadmap authority

**This section is the implementation schedule for specifications `00`–`06`.** It supersedes any phase assignment in a companion spec. Upstream dependencies refer to Spec 00 §5: the open asks (§5.1), items awaiting a release (§5.2) and what 0.3.0 closed (§5.3).

| Capability / obligation | Phase | Upstream dependency (Spec 00 §5) |
| :--- | :--- | :--- |
| **11 golden conformance vectors + Lean 4 and TS reference evaluators** | **Phase 0** | — |
| **Ordered resource kernel, and escrow as a module** | **Phase 1** | — |
| **Effects through `chronolog/effects`, Chronolog checkpoints, evidence shown per domain** | **Phase 2** | ask 6 |
| **`crl-interpreter.wasm` called from the economic reducer, extended `nanoda-lean4.wasm` (`chronolog-proof-cert/v2`), a step run over its witness (Spec 07)** | **Phase 3** | `CR-6`, `CR-8`; ask 7 |
| **Fixed committee anchor policy (`n = 4, 7, 13`), `bft-qc` offline evidence with the `[4,1,1,1]` vector, Carol offline verification (Options A and B), imports between ledgers** | **Phase 4** | — |
| **Substantive proof-backend qualification and benchmarks** | **Phase 5** | `CR-8` |
| **Domains on the `settled-sequence` lane (`bft-qc`, `sequencer` verifiers)** | **Phase 4** | — (under steady traffic: ask 1; replacing the signers of the authority too: ask 2) |
| **Stake-weighted economic consensus, fee markets, slashing** | **Phase 6** | — |
| **Mesh, shared sequencer, parent-enforced rollups, validiums (Path C)** | **Phase 7** | — |
| **Unique units, delegated capabilities, allowances with period limits, revocation, runtime definitions** | **Phase 1–2** (in the kernel; proofs as Spec 03 §6.3 states) | — |

**What exists at HEAD:**

* Phase 0: the Lean model and oracle (`formal/lean`) and the TS evaluators (`packages/core`, `packages/crl-ref`, `packages/ledger-program`) agree on the 11 golden vectors (§5), tables roots included (`Prolly.lean` computes the prolly root; `conformance/prolly-parity.test.ts` pins Node against the `chronolog:prolly` builtin).
* Phase 1: the kernel (`executeTransition`, Spec 03), which knows no module, on a page log through `LedgerSession`; escrow as a module of `@chronolog-ledger/kit`.
* Phase 2: effects through `chronolog/effects` in the same fact; Chronolog checkpoint export and install (`installLedgerCheckpoint`); a ledger's record, and running it (`record.ts`). No UI that shows evidence per domain.
* Phase 3: `crates/crl-interpreter` and its wasm build, called through `chronolog:wasm` by every binding (`predicates: 'wasm'`); three-way transition parity Lean / reference / wasm on the vectors (`conformance/transition-parity.test.ts`); a disputed step run over its witness (`packages/ledger-program/src/judge.ts`, `conformance/judge-parity.test.ts`). No `nanoda` checker and no fuzz campaign.
* Phase 4: a fixed committee anchor policy with `n = 4` and offline QC evidence with `[4, 1, 1, 1]` (`examples/committee-demo`); imports in the page-log flow and the `bridge` module (`examples/bridge-demo`). Ledgers on the `settled-sequence` lane with one orderer, a crash-tolerant or a Byzantine committee (Spec 00 §3.4), tested with members that crash, lie, weigh differently or are replaced, in committees up to 7 (`packages/runtime/src/ordered-*.test.ts`). Committees of 13 are not exercised.
* Phase 5: nothing in this repository. Chronolog has a prototype that proves batches of plain payments, and circuits for single statements (`docs/PROOFS_BY_DESIGN.md`).
* TLA+: `formal/tla/MixedDomainIsolation.tla` (escrow facts pin an authority cut: `CutPinnedAuthoritySafety`, `DocumentBinding`, `CollabRewindZeroImpactOnResources`) and `formal/tla/AnchorConsumption.tla` (weighted-anchor consumption).

### 4.2 Phase 0–7 delivery plan and decision gates

| Phase | Ledger deliverables | Upstream | Formal milestones | Decision gate |
| :--- | :--- | :--- | :--- | :--- |
| **Phase 0 — Reference Foundation** | Lean 4 (`formal/lean/`) and TS (`packages/core`, `packages/crl-ref`, `packages/ledger-program`) reference evaluators for the ledger CBOR profile, hashing, resources, `CRL` AST and cost semantics, and the escrow module; **all 11 golden vectors (§5)**. | — | Spec model + 11 vectors | Lean and TypeScript give **bit-identical** bytes, `txId`, tables roots, rejections and effects on every golden vector, including `GV-11` (two escrows, one payout), `GV-12` (locked beneficiary output) and `GV-18` (what a certificate counts for). Wire tags freeze only after this gate. |
| **Phase 1 — Restricted Ordered Resource Prototype** | Resource kernel on an authored-order page-log domain; fungible amounts and unique units; capabilities with limits, delegation and revocation; signed statements; output allocation; the escrow module; the conservation checker; a refused transition leaves the state unchanged. | — | `FM-1` *(restricted)*, `FM-2a`, `FM-3` *(restricted)*, `FM-4` | Zero-`sorry` Lean proofs for restricted `FM-1`/`FM-2a`/`FM-3`/`FM-4`; full and witness-based execution parity; host faults raise `HostFaultError`, never a rejection code. |
| **Phase 2 — Mixed Domains & Policy Integration** | `collab` and `ledger` as authored-order domains of one page log; the economic reducer as a pinned QuickJS module (`packages/ledger-program`); a UI that shows evidence per domain; effects through `chronolog/effects`; Chronolog checkpoint restore; the further modules of the kit. | ask 6 | `FM-1`/`FM-3` *(general)*, `FM-5`, `FM-6` | Late offline edits leave the escrow unchanged (`examples/escrow-demo`), checkpoint install from an owner-signed claim, and `MixedDomainIsolation.tla` green; `tendriller` suite green. |
| **Phase 3 — Portable WASM, Extended `nanoda` & Stateless Witnesses** | Float-free `#![no_std]` Rust `crates/crl-interpreter/` (`crl-interpreter.wasm`) called by the economic reducer through `chronolog:wasm`; a step run again over the nodes it reads (`judge.ts`; Spec 07); `chronolog-proof-cert/v2` checked by extended `nanoda-lean4.wasm`; static WASM CI on Node 24, Chromium and `workerd`. | `CR-6`, `CR-8`; ask 7 | `FM-7` | Bit-identical execution and proof checking across Node 24, Chromium and `workerd`; `FM-7` three-way parity (Lean 4, TS reference, `crl-interpreter.wasm`) on ≥100k fuzz cases; measured witness distributions (min/p50/p95/max) on the 100k-object / 10k-principal workload. |
| **Phase 4 — Fixed Committee & Minimal Core Demo** | Fixed ML-DSA-65 committee anchor policy (`n = 4, 7, 13`) for `ledger`; `SettlementQC` checked offline, with the `[4, 1, 1, 1]` vector; imports of attested state in the page-log flow, each used once by whoever acts on it; the escrow and committee demos and Carol's offline verifier (Options A and B). | — | `FM-2b`, `FM-8` *(all 8 complete)* | `[4, 1, 1, 1]` green for `verifySettlementQC` and for `decideDomain`; fault-injection and equivocation tests green; wire, CPU and storage benchmarks over 10k final-cut advances recorded; Carol verifies offline on Node, Chromium and `workerd` (Options A and B); `pnpm test` green here and the `chronolog` and `tendriller` suites green. |
| **Phase 5 — PQ Proof Experiments (`CR-8`)** | Register a real backend for one bounded `CRL` resource transition; benchmark prover/verifier latency, receipt bytes and memory on Node, Chromium and `workerd` against the `proofs/sequence/` baseline (~224 KB, 90–302 ms); evaluate Plonky3 / WHIR and periodic quorum compression. | `CR-8` | Circuit soundness spec | Practical verifier latency and memory on all 3 runtimes **and** an independently reviewed QROM + BHT security argument for one fixed parameter set before value movement. |
| **Phase 6 — Economic Consensus** | Stake-weighted validator sets (weighted anchors), fee policies, objective slashing accounting, weak-subjectivity light-client model, governed validator changes (a rotated domain record, Spec 00 §3.1). | ask 1 | Validator-change and weak-subjectivity TLA+ | Independent economic and security audit and formal safety/liveness review of validator changes, fee separation and weak-subjectivity bounds. |
| **Phase 7 — Mesh, Shared Sequencer & Rollups (Path C)** | Cross-domain value movement protocols, parent-enforced rollup transition verification, public batch DA obligations, unilateral exit/redemption enforcement, optional validium profiles. | — | Cross-domain conservation and exit proofs | Formally stated availability, validity/dispute and unilateral exit obligations verified end to end without trusted bridge operators. |

### 4.3 The eight formal milestones (`FM-1` – `FM-8`)

| ID | Formal milestone | Tooling | Phase | Phase 0–1 restricted obligation | Phase 2+ general obligation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`FM-1`** | **Universal conservation** | Lean 4 | Ph 1 | For every accepted transition and any predicate: checked `U256` conservation of each fungible resource, one-to-one conservation of units, no unit minted twice (Spec 03 T1). | — |
| **`FM-2`** | **Unique resource consumption** | Lean 4 + TLA+ | Ph 1 (`FM-2a`) / Ph 4 (`FM-2b`) | **`FM-2a`:** no `(ObjectId, version)` consumed twice in a domain's accepted transitions; no `immutable` object consumed. | **`FM-2b`:** exclusivity under the domain's finality verifier: anchor quorums with `2q > W + f` (`AnchorFinality.tla` upstream; `formal/tla/AnchorConsumption.tla` for weighted anchors), and `bft-qc` with `f < W/3` once the `settled-sequence` lane exists. |
| **`FM-3`** | **Authorization & allocation** | Lean 4 | Ph 1 / Ph 2 | State-derived required predicates, one `OwnershipGuard`, capability limits over any run, attenuation, revocation, one allocation per output, and the escrow module's payout, whatever else its transition contains (Spec 03 T3). | — |
| **`FM-4`** | **Deterministic rejection & fault isolation** | Lean 4 | Ph 1 | A pure total staged `step` with canonical rejection precedence: every rejection leaves the ledger state unchanged; missing content is a fault outside `step` and never a rejection code. | — |
| **`FM-5`** | **Prefix stability & mixed-domain non-interference** | TLA+ + Lean 4 | Ph 2 | *(Single-domain final-cut stability in Phase 1.)* | `collab` edits never alter `ledger` (`MixedDomainIsolation.tla`; `transition_stays_home` in Lean). Effect release reads only final state. |
| **`FM-6`** | **Checkpoint continuation equivalence** | Lean 4 | Ph 2 | — | Installing a verified Chronolog checkpoint at final cut `T` and folding the tail gives the same ledger state as replay from genesis. |
| **`FM-7`** | **3-way execution equivalence** | Lean 4 + differential CI | Ph 3 | *(Lean 4 ↔ TS parity on the golden vectors in Phase 0.)* | `crates/crl-interpreter` (`crl-interpreter.wasm` on Node 24, Chromium, `workerd`) and `@chronolog-ledger/crl-ref` match Lean 4 `CRL.evalProgram` and exact cumulative cost on all golden vectors + ≥100k fuzz cases; extended `nanoda-lean4.wasm` verifies pinned semantics, the extracted AST and policy-supplied propositions. |
| **`FM-8`** | **Fork non-redemption & migration continuity** | Lean 4 | Ph 4 *(core theorem in Ph 2)* | — | An unrestricted fork (`branchId ≠ parentId`) is never taken for the parent by whoever names the parent's log, without a verified migration directive (Spec 03 §4.3) that carries consumed objects, used imports and open escrows. |

### 4.4 Explicit non-goals (deferred to `docs/candidates/`)

Everything below is excluded from Phases 0–4 and kept as candidate research in [`docs/candidates/`](../candidates/README.md) until its gate passes:

| Deferred feature | Candidate spec | Gate before reconsidering |
| :--- | :--- | :--- |
| Five parallel implementation tracks | `docs/candidates/00-ARCHITECTURE.md` | Replaced by sequential evidence-gated Phases 0–7. |
| Non-fungible tokens, generalized `DelegateCap`, allowances and allowance bonds | Spec 03 | Formal attenuation lattice (for `DelegateCap`), shared depletion/priority accounting (for bonds), and a dedicated profile activation. |
| Crash-fault (Raft-style) finality verifier | — | Its own specification, proof and qualification suite. |
| Economic PoS, native tokenomics, & automatic correlated slashing | `03-CONSENSUS-AND-CENSORSHIP.md`, `06-MAINNET-AND-DX.md` | Phase 4 fixed-committee qualification + Phase 6 economic audit. |
| EIP-1559 fee markets & state storage rent | `02-LEDGER-VM.md`, `06-MAINNET-AND-DX.md` | Phase 6 economic consensus design. |
| FOCIL (inclusion-list consensus) | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + independent liveness & accountability proof under the domain's finality verifier. |
| Threshold-encrypted mempools | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + separate confidential reveal/execution frontier specification. |
| Dual Lean + Rust contract compilers & synchronous reentrant VM | `01-TOTAL-CONTRACTS.md`, `02-LEDGER-VM.md` | Superseded for the core by directly interpreted `CRL`; optional Rust-to-`CRL` frontend only after Phase 4. |
| General-purpose RISC-V zkVM & three production STARK circuits | `05-PQ-ZK-LAYER.md` | Phase 5 bounded `CRL` transition benchmarks + reviewed QROM/BHT security argument. |
| Optimistic bisection fraud-proof games & erasure-coded DA sampling | `04-MESH-L2-BRIDGES.md` | Phase 4 bounded transition language + Phase 7 full public-DA rollup baseline. |
| Arbitrary cross-log asset routing & shielded privacy pools | `04-MESH-L2-BRIDGES.md`, `05-PQ-ZK-LAYER.md` | Phase 5 zero-knowledge hiding proofs + Phase 7 parent-enforced exit rules. |
| Constitutional Mainnet launch configuration | `06-MAINNET-AND-DX.md` | All gates in Phases 0–6 green + external audit. |

---

## 5. Phase 0 Golden Conformance Vectors (11 Vectors)

No wire tag, CBOR schema, preimage tag or opcode numbering in Specs `00`–`06` freezes until the Lean 4 evaluator (`formal/lean/`, `lake exe crl-oracle`) and the TypeScript evaluators give **bit-identical** bytes, digests, outcomes and rejection codes on all **11 golden vectors** (`conformance/golden-vectors.test.ts`). Vector IDs are stable; a deleted vector's ID is not reused (`GV-03`, `GV-04`, `GV-05`, `GV-14`, `GV-15`, `GV-16`, `GV-17` are deleted). From `GV-07` on, every transition vector also compares the ledger's tables root (§2.2 of Spec 00) with the one Lean computes: after the transition, and before it where the vector names a pre-state.

| ID | Golden vector | Scenario | Required behavior (equal to the Lean oracle) |
| :--- | :--- | :--- | :--- |
| **`GV-01`** | **Principal derivation** | The fixture ML-DSA-65 public key of Alice | The 32-byte `SHA-256("chronolog/principal/v1" ‖ pubKey[1952])`. |
| **`GV-02`** | **Canonical transaction** | A transfer of Alice's 100 `TEST_USD`: a fresh 70 to Bob, a successor 30 to Alice, and an immutable receipt whose datum names `outputOrdinal` 0 | Identical `IntentBody` CBOR, `txId`, `sigPayload`, materialized `ObjectId`s and versions. |
| **`GV-06`** | **Authority cut and revocation** | The GV-07 transfer pinned to a first authority cut; then a spend of Alice's successor pinned to a later cut, where Alice's key is withdrawn | First accepted; second refused at stage 2 with `auth:unknown_principal`. Neighbours: with the key present, accepted; with Alice in the binding's `revokedPrincipals`, `auth:revoked`; naming the first cut while the binding is at the later one, `auth:authority_cut_mismatch`. |
| **`GV-07`** | **Valid transfer** | 100 `TEST_USD` of Alice's to 70 for Bob (fresh) and 30 for Alice (successor) | Accepted with the same statement fuel and tables root. |
| **`GV-08`** | **Duplicate consumption** | A different transfer of the same input; the same transfer again | `object:already_consumed`; `intent:duplicate_already_committed`. The state is unchanged and the tables root equals GV-07's. |
| **`GV-09`** | **Escrow lock** | Locking 100 `TEST_USD` under a signed agreement (deadline 500) | Accepted; identical `txId`, escrow `ObjectId`, statement digest and tables root. |
| **`GV-10`** | **Authorized release** | `Release` at 300 < 500, Bob's output allocated to the escrow | Accepted with one `ledger.consumed` effect naming the escrow and Bob's 100. |
| **`GV-11`** | **Two escrows, one payout** | One transition spending two 100 `TEST_USD` escrows payable to Bob, with one 100 output to Bob and one 100 output to another principal | `predicate:rejected(1008)`, however the outputs are allocated. With two outputs to Bob, one for each, accepted. |
| **`GV-12`** | **Locked beneficiary output** | `Release` paying into `ownedByPredicate`, a `sharedByPredicate` guard, or `immutable` | `predicate:rejected(1008)` for each. |
| **`GV-13`** | **Deadline boundary** | `Release` and `Refund` at 499, 500 and 501 with deadline 500 | 499: Release accepted, Refund `predicate:rejected(1007)`; 500 and 501: Release `predicate:rejected(1005)`, Refund accepted. |
| **`GV-18`** | **What a certificate counts for** | A committee of weights `[4, 1, 1, 1]` signs a state, in every subset that matters | Accepted only above two thirds of the weight, without a bit nobody has, for the cut the reader asked for and the state that was signed (`qc:insufficient_weight`, `qc:nonzero_bitmap_padding`, `qc:context_mismatch`, `qc:invalid_signature`). |

The same suite checks SHA-256 against Node's `crypto`, refuses float and non-canonical CBOR, and checks the escrow's static step bound. `conformance/prolly-parity.test.ts` pins the Chronolog code the vectors rest on: the empty tables root, Node against the `chronolog:prolly` builtin, Chronolog's proof verifier against Lean's, and the prolly fuel per fact.

---

## 6. Repository Layout (`/home/werg/chronolog-ledger`)

### 6.1 Upstream vs. downstream

`chronolog-ledger` is a separate repository pinned to a Chronolog release from npm (Spec 00):

* **Upstream (`/home/werg/chronolog`):** page logs and authored order, anchor finality (`AnchorBook`, `decideDomain`, `SettlementPolicy`), canonical CBOR, ML-DSA-65, checkpoints, `chronolog/effects`, `chronolog:wasm`, the zk sequence verifier (Spec 00 §4), plus the asks of Spec 00 §5.
* **Downstream (`/home/werg/chronolog-ledger`):** the interpreter's registration; the resource and capability model; the kit's modules; the ledger CBOR profile and preimages; `CRL` and `crates/crl-interpreter`; the economic reducer program; the conservation checker; imports between ledgers; what a committee signs; the ledger's record; Lean 4 / TLA+ models (`FM-1`–`FM-8`); the golden vector harness; the demos.

### 6.2 Directory layout

```text
/home/werg/chronolog-ledger/
├── README.md
├── AGENTS.md
├── package.json                        # pnpm workspace (packages/*, conformance, examples/*)
├── scripts/check-crl-wasm.sh           # Builds and checks the pinned interpreter
├── docs/
│   ├── specs/                          # Active specs
│   ├── reviews/                        # Architectural reviews
│   └── candidates/                     # Deferred Phase 5–7 research drafts
├── formal/
│   ├── lean/                           # Lean 4 project
│   │   ├── lakefile.toml               # library ChronologLedger + exe crl-oracle
│   │   ├── ChronologLedger/            # Sha256, Cbor, Prolly: hashes, strict CBOR, the tables tree
│   │   │                               # Canonical, ProllyPath: CBOR is read one way; a path into the tree says what is in it
│   │   │                               # CrlAst, CrlEval, CrlCodec, CrlSound: the predicate language
│   │   │                               # Objects, Rules, Order, Capabilities, Conservation, View, Kernel: the transition
│   │   │                               # Accounting, History, GrantHistory, Authorization, Settlement: its proofs
│   │   │                               # Escrow, EscrowProofs: the escrow module
│   │   │                               # Vault, VaultData, VaultRules, VaultPays, VaultProofs: the vault module
│   │   │                               # Vesting, VestingProofs, Treasury, TreasuryProofs: the vesting, treasury and motion modules
│   │   │                               # Offers, Office, Hold, Person, each with its Proofs: offers and orders, offices, holds, a person's account
│   │   │                               # KitTerms: what the kit's helpers say when they hold
│   │   │                               # Disputes, Checked, CheckedData, CheckedRules, CheckedProofs: findings and the checked vault
│   │   │                               # CrlTerms: what a program's terms say when they hold
│   │   │                               # Effects, SettlementQc, WeightedQuorum: effects, and what a committee signs
│   │   └── Oracle/                     # Main.lean, Parity.lean: `lake exe crl-oracle`
│   └── tla/                            # MixedDomainIsolation (FM-5), AnchorConsumption (weighted anchors)
├── crates/
│   └── crl-interpreter/                # Float-free #![no_std] WASM shell (arena, exports)
│       └── core/                       # The evaluator: safe Rust, no unsafe, no allocator (docs/RATTLE.md)
├── packages/
│   ├── core/                           # Ledger CBOR, preimages, domain declarations and anchor
│   │                                   # finality adapters, types, committee.ts (verifySettlementQC), imports.ts
│   ├── crl-ref/                        # CRL AST and reference evaluator (ast.ts, eval.ts)
│   ├── ledger-program/                 # The pinned reducer: kernel, capabilities, conservation, state (tables tree),
│   │                                   # view (what predicates see), node-tables.ts (Node's prolly backing), bundle
│   ├── kit/                            # Modules and the language to write them: dsl, intent, escrow; testing helpers
│   └── runtime/                        # LedgerSession on a page log, the wasm interpreter host, attest.ts (what a
│                                       # committee signs), record.ts (a ledger's record, and running it)
├── conformance/                        # Golden vectors, transition parity, capabilities, the Chronolog package,
│                                       # native and Rust parity, the judge, prolly parity, WASM parity, CRL arena
└── examples/
    ├── escrow-demo/                    # The purchase escrow on a hostless page log
    ├── committee-demo/                 # Committee anchors and Carol's offline QC check
    └── bridge-demo/                    # An asset on another ledger's page log, back, and out of a silent one, with a change of committee
```
