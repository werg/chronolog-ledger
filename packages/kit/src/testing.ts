import {
  committeeConfigHash, equalBytes, executionAttestationPreimage, KERNEL, mldsa65PublicKeyFromSeedSync, resourceId, settlementQC, sha256, toHex, utf8, verifyMLDSA65Sync,
  type Capability, type CapabilitySpec, type CommitteeConfig, type ExecutionSignable, type ImportSource, type ImportedRow, type LedgerImport, type LedgerRules, type ObjectRef, type OwnershipGuard, type ResourceDescriptor, type ResourceEntry, type SignedStatement,
  type Transaction, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  bytesBrought,  accountKey, emptyState, executeTransition, findingHolds, genesisState, History, LedgerState, ledgerStateRoot, proveObject, proveRow, type BatchContext, type LedgerGenesis, type PredicateRunner, type RulesHost, type TransitionResult,
} from '@chronolog-ledger/ledger-program'
import { runProgram } from '@chronolog-ledger/crl-ref'
import { escrow, lockEscrow, settleEscrow, signEscrowAgreement, type EscrowAgreement } from './escrow.js'
import { buildIntent, carriedBy, keySigner, NO_DATUM, signIntent, signTransition, type IntentPlan, type LedgerRef, type LedgerTerms, type Signer } from './intent.js'

/** A principal with a real ML-DSA-65 key from a fixed seed. For tests and examples only. */
export function testSigner(name: string): Signer {
  const seed = sha256(utf8('chronolog-ledger/test-signer/' + name))
  return keySigner({ publicKey: mldsa65PublicKeyFromSeedSync(seed), signingSeed: seed })
}
export const owned = (who: Signer): OwnershipGuard => ({ kind: 'ownedByPrincipal', principalId: who.principalId })
export function capability(spec: CapabilitySpec, more: Partial<Capability> = {}): Capability {
  return { spec, limits: { total: null, perTx: null, period: null }, temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null }, minAuthorityCutMs: 0n,
    delegationDepth: 0, lineage: [], ...more }
}

/** The interpreter of every ledger here: the reference evaluator. */
export const reference: PredicateRunner = { runProgram: (p, ctx, _redeemer, limit) => runProgram(p, ctx, limit) }
export const TEST_HOST: RulesHost = { verifySignature: verifyMLDSA65Sync, interpreter: () => reference }
/** The ledger `TestLedger` is. */
export const TEST_LEDGER: LedgerTerms = { logId: sha256(utf8('test-log')), domainId: 'ledger', authorityCutMs: 1n, maxFuel: 10_000_000n }

/** A ledger in memory that runs the kernel directly, one transition at a time. */
export class TestLedger {
  readonly ref: LedgerTerms
  /** The ledgers and committees this one's authority configured. */
  sources: readonly ImportSource[] = []
  /** Who has which role on the log. */
  roles: readonly (readonly [who: Uint8Array, role: string])[] = []
  now = 1000n
  state: LedgerState
  programs: 'open' | 'genesis' = 'genesis'
  private count = 0

  constructor(readonly signers: Signer[], genesis: Omit<LedgerGenesis, 'logId' | 'domainId'> = {}, ref: LedgerRef & { maxFuel?: bigint } = TEST_LEDGER) {
    this.ref = { maxFuel: TEST_LEDGER.maxFuel, ...ref }
    this.state = new LedgerState(this.ref.logId, this.ref.domainId, { ...emptyState(), ...genesisState({ ...this.ref, ...genesis }) })
  }
  descriptor(issuer: Signer, name: string, more: Partial<ResourceDescriptor> = {}): ResourceDescriptor {
    const salt = sha256(utf8(name))
    return { resourceId: resourceId(this.ref.logId, this.ref.domainId, issuer.principalId, salt), kind: 'fungible', originLogId: this.ref.logId,
      originDomainId: this.ref.domainId, issuerPrincipalId: issuer.principalId, salt, displayDecimals: 0, supplyPolicy: 'capability-controlled',
      maxSupply: null, policyPredicateRef: null, metadataDigest: sha256(utf8(name)), ...more }
  }
  /** The context of one more fact, authored now, that brings `intent` and what is `carried` with it. */
  context(intent: TransitionIntent, carried: { statements?: readonly SignedStatement[]; imports?: readonly LedgerImport[]; evidence?: readonly Uint8Array[] } = {}, more: Partial<BatchContext> = {}): BatchContext {
    const keys = this.signers.map(s => s.publicKey)
    return { effectiveTimeMs: this.now, factId: sha256(utf8('fact-' + ++this.count)), remainingStatementFuel: this.ref.maxFuel,
      authority: { authorityCutMs: this.ref.authorityCutMs, keys,
        programs: this.programs, sources: this.sources,
        caps: this.roles.map(([who, role]) => [who, utf8(role)] as const) },
      verifySignature: verifyMLDSA65Sync, effectId: slot => toHex(sha256(utf8(slot))),
      statements: carried.statements ?? [], imports: carried.imports ?? [],
      findings: { evidence: carried.evidence ?? [], holds: findingHolds(TEST_HOST) }, bytes: bytesBrought({ intent, keys, ...carried }), ...more }
  }
  /** Its history, when others check it (`checkable`). */
  history: History | null = null
  /** From now on this ledger follows rules others can check, and remembers its steps. `home` has the vault. */
  checkable(home: TestLedger, more: Partial<LedgerRules> = {}): LedgerRules {
    const rules: LedgerRules = { kernel: KERNEL, ...this.ref, crl: new Uint8Array(32), programs: this.programs, revokedPrincipals: [], sources: this.sources,
      holders: this.roles.map(([principalId, role]) => ({ principalId, role })), home: home.ref, ...more }
    this.history = new History(rules, this.state, this.now, TEST_HOST, () => home.state)
    return rules
  }
  /** A plan as the transaction it makes, with every key it needs. */
  transaction(plan: IntentPlan): Transaction {
    const { evidence: _, ...t } = signTransition(this.ref, plan, this.signers)
    return t
  }
  sign(plan: IntentPlan): TransitionIntent { return signIntent(buildIntent(this.ref, plan), this.signers) }
  /** Run a plan without keeping its result. */
  try(plan: IntentPlan, more: Partial<BatchContext> = {}): TransitionResult {
    const intent = this.sign(plan)
    return executeTransition(this.state, intent, this.context(intent, carriedBy(this.ref, plan), more))
  }
  /** Run a plan, keep its state and return its outputs; throws the refusal code. */
  apply(plan: IntentPlan): VersionedObject[] {
    const result = this.history ? this.history.add(this.transaction(plan), { atMs: this.now, factId: sha256(utf8('fact-' + ++this.count)), author: 'aa', commandId: 'c' + this.count, partition: 'public' }) : this.try(plan)
    if (!result.ok) throw new Error(result.code)
    this.state = result.state
    return result.outputs
  }
  /** What another ledger may import of this one: an object, or a row, of its state as attested by `committee` with the keys of `signers`. */
  async export(what: ObjectRef | ImportedRow, committee: CommitteeConfig, signers: readonly Signer[], more: Partial<ExecutionSignable> = {}): Promise<LedgerImport> {
    const none = new Uint8Array(32), attestation: ExecutionSignable = { logId: this.ref.logId, domainId: this.ref.domainId, contractHash: none,
      committeeConfigHash: committeeConfigHash(committee), executedThroughMs: this.now, executedInputFrontierHash: none, executionFrontierHash: none,
      domainStateRoot: ledgerStateRoot(this.state), ...more }
    const certificate = settlementQC(committee, 'execution', m => signers.find(s => equalBytes(s.principalId, m.principalId))?.sign(executionAttestationPreimage(attestation)))
    const certified = { attestation, certificate, committee }
    return 'kind' in what ? await proveRow(this.state, certified, what) : await proveObject(this.state, certified, what.objectId)
  }
  balance(who: Signer, resource: { resourceId: Uint8Array }): bigint {
    return this.state.accounts.get(accountKey(who.principalId, resource.resourceId))?.balance ?? 0n
  }
  /** The refusal code of a plan, or `accepted`. */
  outcome(plan: IntentPlan): string {
    const result = this.try(plan)
    return result.ok ? 'accepted' : result.code
  }
}

/** A ledger with one fixed-supply currency, `coins` objects of `amount` the buyer owns, and escrow purchases between two parties. */
export function purchase<L extends LedgerRef>(ledger: L, buyer: Signer, seller: Signer, options: { coins?: number; amount?: bigint; deadlineMs?: bigint; arbiter?: Signer } = {}) {
  const amount = options.amount ?? 100n, salt = sha256(utf8('TEST_USD'))
  const usd: ResourceDescriptor = { resourceId: resourceId(ledger.logId, ledger.domainId, buyer.principalId, salt), kind: 'fungible', originLogId: ledger.logId,
    originDomainId: ledger.domainId, issuerPrincipalId: buyer.principalId, salt, displayDecimals: 0, supplyPolicy: 'fixed', maxSupply: null,
    policyPredicateRef: null, metadataDigest: sha256(utf8('Test dollars')) }
  const asset: ResourceEntry = { resourceId: usd.resourceId, amount }
  const coins = Array.from({ length: options.coins ?? 1 }, (_, i): VersionedObject => ({ objectId: sha256(utf8('coin ' + i)), version: 0n,
    domainId: ledger.domainId, ownership: owned(buyer), resources: [asset], datum: NO_DATUM, capability: null,
    provenance: { originLogId: ledger.logId, originDomainId: ledger.domainId, createdTxId: sha256(utf8('genesis')) } }))
  return {
    ledger, buyer, seller, usd, coins,
    genesis: { logId: ledger.logId, domainId: ledger.domainId, programs: [escrow], resources: [usd], objects: coins } satisfies LedgerGenesis,
    /** The terms over `documentDigest`, signed by both. */
    agree(documentDigest: Uint8Array) {
      const deal: EscrowAgreement = { buyer: buyer.principalId, seller: seller.principalId, arbiter: options.arbiter?.principalId ?? null, asset,
        deadlineMs: options.deadlineMs ?? 500n, documentDigest }
      return { deal, statement: signEscrowAgreement(ledger, deal, buyer, seller) }
    },
    lock: (coin: ObjectRef, { deal, statement }: SignedDeal): IntentPlan => ({ signers: [buyer.principalId], inputs: [{ object: coin }],
      statements: [statement], outputs: [lockEscrow(ledger, deal, statement)] }),
    settle(escrowed: ObjectRef, { deal }: SignedDeal, how: 'Release' | 'Refund', by: Signer = buyer): IntentPlan {
      const { input, output } = settleEscrow(escrowed, deal, how)
      return { signers: [by.principalId], inputs: [input], outputs: [output] }
    },
  }
}
export interface SignedDeal { deal: EscrowAgreement; statement: SignedStatement }
export type Purchase = ReturnType<typeof purchase>
