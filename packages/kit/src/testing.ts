import {
  committeeConfigHash, described, encodeBalance, encodeGrantRecord, encodeLedgerCbor, encodeResourceDescriptor, encodeSupplyRecord, encodeTransaction, encodeVersionedObject, equalBytes,
  executionAttestationPreimage, heldRef, isUnits, mldsa65PublicKeyFromSeedSync, onceId, settlementQC, sha256, toCbor, toHex, utf8,
  type Capability, type CapabilitySpec, type CommitteeConfig, type ExecutionSignable, type ImportSource, type IntentBody, type ImportedRow, type LedgerConfig, type LedgerImport, type LedgerRules, type ObjectRef,
  type OwnershipGuard, type ResourceDescriptor, type ResourceEntry, type SignedStatement, type Transaction, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { encodeProgram, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { CHECKABLE_FUEL } from '@chronolog-ledger/ledger-program/work'
import { balanceKey, boundOf, History, LedgerState, objectKey, outputsOf, proveRow, rulesOf, topic, type Outcome, type Row } from '@chronolog-ledger/ledger-program/world'
import { escrow, lockEscrow, settleEscrow, signEscrowAgreement, type EscrowAgreement } from './escrow.js'
import { buildIntent, carriedBy, keySigner, NO_DATUM, signTransition, type Held, type IntentPlan, type LedgerRef, type LedgerTerms, type Signer } from './intent.js'

/** A principal with a real ML-DSA-65 key from a fixed seed. For tests and examples only. */
export function testSigner(name: string): Signer {
  const seed = sha256(utf8('chronolog-ledger/test-signer/' + name))
  return keySigner({ publicKey: mldsa65PublicKeyFromSeedSync(seed), signingSeed: seed })
}
export const owned = (who: Signer): OwnershipGuard => ({ kind: 'ownedByPrincipal', principalId: who.principalId })
/** `giver`: who grants it, or the issuer of what it mints or burns. */
export function capability(giver: Pick<Signer, 'principalId'>, spec: CapabilitySpec, more: Partial<Capability> = {}): Capability {
  return { spec, giver: giver.principalId, limits: { total: null, perTx: null, period: null }, temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null }, minAuthorityCutMs: 0n,
    delegationDepth: 0, lineage: [], ...more }
}

/** What a ledger starts from. */
export interface Start {
  programs?: readonly Program[]
  resources?: readonly ResourceDescriptor[]
  objects?: readonly VersionedObject[]
  accounts?: readonly Withdrawal[]
}
const NO_KEY = new Uint8Array()
/** Its rows, as the rules would write them. Whether anybody may start a ledger so is another matter (`conformance/genesis.test.ts`). */
export function startRows({ programs = [], resources = [], objects = [], accounts = [] }: Start): Row[] {
  const supply = new Map(resources.map(d => [toHex(d.resourceId), 0n])), add = (id: Uint8Array, n: bigint) => { supply.set(toHex(id), (supply.get(toHex(id)) ?? 0n) + n) }
  for (const a of accounts) add(a.resourceId, a.amount)
  for (const o of objects) for (const r of o.resources) add(r.resourceId, isUnits(r) ? BigInt(r.units.length) : r.amount)
  return [
    ...programs.map((p): Row => [topic('program', programRef(p)[1]), 'programs', NO_KEY, encodeProgram(p)]),
    ...resources.map((d): Row => [topic('asset', d.resourceId), 'definitions', NO_KEY, encodeLedgerCbor(encodeResourceDescriptor(d))]),
    ...resources.map(({ resourceId }): Row => { const n = supply.get(toHex(resourceId))!; return [topic('supply', resourceId), 'supply', NO_KEY, encodeLedgerCbor(encodeSupplyRecord({ totalMinted: n, totalBurned: 0n, circulating: n }))] }),
    ...accounts.map((a): Row => [...balanceKey(a.principalId, a.resourceId), encodeBalance(a.amount)]),
    ...objects.map((o): Row => [...objectKey(heldRef(o)), encodeLedgerCbor(encodeVersionedObject(o))]),
    ...objects.flatMap(({ objectId, capability: c }): Row[] => c
      ? [[topic('account', c.giver), 'grants', objectId, encodeLedgerCbor(encodeGrantRecord({ limits: c.limits, lineage: [], revoker: c.giver, revoked: false, used: 0n, period: 0n, usedInPeriod: 0n }))]] : []),
    ...objects.flatMap(o => o.resources.flatMap(r => isUnits(r) ? r.units.map((u): Row => [topic('supply', r.resourceId), 'units', u, encodeLedgerCbor(toCbor({ mintTxId: o.provenance.createdTxId }))]) : [])),
  ]
}

/** The ledger `TestLedger` is. */
export const TEST_LEDGER: LedgerTerms = { logId: sha256(utf8('test-log')), domainId: 'ledger', authorityCutMs: 0n, maxFuel: 10_000_000n }
export interface TestResult extends Outcome { readonly outputs: VersionedObject[] }

/** A ledger in memory that runs the program of a replica, one transaction at a time. */
export class TestLedger {
  ref: LedgerTerms
  /** The ledgers and committees this one's authority configured. */
  sources: readonly ImportSource[] = []
  now = 1000n
  state: LedgerState
  programs: 'open' | 'genesis' = 'genesis'
  private count = 0

  constructor(readonly signers: Signer[], start: Start = {}, ref: LedgerRef & { maxFuel?: bigint } = TEST_LEDGER) {
    this.ref = { maxFuel: TEST_LEDGER.maxFuel, ...ref }
    this.state = LedgerState.from(startRows(start))
  }
  descriptor(issuer: Signer, name: string, more: Partial<ResourceDescriptor> = {}): ResourceDescriptor {
    return described({ kind: 'fungible', originLogId: this.ref.logId, originDomainId: this.ref.domainId, issuerPrincipalId: issuer.principalId, salt: sha256(utf8(name)),
      displayDecimals: 0, supplyPolicy: 'capability-controlled', maxSupply: null, policyPredicateRef: null, metadataDigest: sha256(utf8(name)), ...more })
  }
  /** Its history, when others check it (`checkable`). */
  history: History | null = null
  private home: LedgerConfig['checkable'] = null
  get rules(): LedgerRules { return this.history?.rules ?? rulesOf(this.ref, { maxFuel: this.ref.maxFuel, programs: this.programs, sources: this.sources, checkable: this.home }) }
  /** From now on this ledger follows rules others can check, and remembers its steps. `home` has the vault. */
  checkable(home: TestLedger, more: Partial<LedgerConfig> = {}): LedgerRules {
    this.home = { home: { logId: home.ref.logId, domainId: home.ref.domainId } }
    if (this.ref.maxFuel > CHECKABLE_FUEL) this.ref = { ...this.ref, maxFuel: CHECKABLE_FUEL }
    const rules = rulesOf(this.ref, { maxFuel: this.ref.maxFuel, programs: this.programs, sources: this.sources, checkable: this.home, ...more })
    this.history = new History(rules, this.state, this.now, () => home.state)
    return rules
  }
  /** A plan that does not say what it carries out once is a new one each time. */
  private once(plan: IntentPlan): IntentPlan { return { ...plan, once: { id: onceId(null, sha256(utf8('once ' + ++this.count)).slice(4)), ...plan.once } } }
  /** A plan as the transaction it makes, with every key it needs, and what shows its findings. */
  sign(plan: IntentPlan): { readonly transaction: Transaction; readonly evidence: readonly Uint8Array[] } {
    const { evidence, ...transaction } = signTransition(this.ref, this.once(plan), this.signers)
    return { transaction, evidence }
  }
  transaction(plan: IntentPlan): Transaction { return this.sign(plan).transaction }
  /** Run a transaction, by itself or as this ledger's next step, without keeping the state. */
  run(transaction: Transaction, evidence: readonly Uint8Array[] = [], step = false): TestResult {
    const id = sha256(utf8('fact ' + ++this.count)), fact = { atMs: this.now, factId: id, request: id }
    const r = step && this.history ? this.history.add(transaction, fact, evidence) : this.state.run(this.rules, { ...fact, transaction: encodeTransaction(transaction) }, evidence)
    return { ...r, outputs: r.ok ? outputsOf(transaction, r.state) : [] }
  }
  /** Run a plan without keeping its result. */
  try(plan: IntentPlan): TestResult {
    const { transaction, evidence } = this.sign(plan)
    return this.run(transaction, evidence)
  }
  /** Run a transaction and keep its state; throws the refusal code. */
  submit(transaction: Transaction, evidence: readonly Uint8Array[] = []): VersionedObject[] {
    const r = this.run(transaction, evidence, true)
    if (!r.ok) throw new Error(r.code)
    this.state = r.state
    return r.outputs
  }
  /** The same with a plan. */
  apply(plan: IntentPlan): VersionedObject[] {
    const { transaction, evidence } = this.sign(plan)
    return this.submit(transaction, evidence)
  }
  bound(payload: Uint8Array): bigint { return boundOf(this.rules, payload) }
  /** What another ledger may import of this one: an object, or a row, of its state as attested by `committee` with the keys of `signers`. */
  export(what: ObjectRef | ImportedRow, committee: CommitteeConfig, signers: readonly Signer[], more: Partial<ExecutionSignable> = {}): LedgerImport {
    const none = new Uint8Array(32), attestation: ExecutionSignable = { logId: this.ref.logId, domainId: this.ref.domainId, contractHash: none,
      committeeConfigHash: committeeConfigHash(committee), executedThroughMs: this.now, executedInputFrontierHash: none, executionFrontierHash: none, domainStateRoot: this.state.root, ...more }
    const certificate = settlementQC(committee, 'execution', m => signers.find(s => equalBytes(s.principalId, m.principalId))?.sign(executionAttestationPreimage(attestation)))
    const certified = { attestation, certificate, committee }
    if ('kind' in what) return proveRow(this.state, certified, what)
    const object = this.state.objects.get(toHex(what.objectId))
    if (!object) throw new Error('ROW_NOT_IN_STATE')
    return proveRow(this.state, certified, { kind: 'object', object })
  }
  balance(who: Signer, resource: { resourceId: Uint8Array }): bigint { return this.state.balance(who.principalId, resource.resourceId) }
  /** The refusal code of a plan, or `accepted`. */
  outcome(plan: IntentPlan): string { return this.try(plan).code }
}

/** The body of a plan as a wallet would make it, with an `once` where the plan has none. */
export const draft = (ledger: LedgerRef, plan: IntentPlan): IntentBody => buildIntent(ledger, { ...plan, once: { id: onceId(null, new Uint8Array(28)), ...plan.once } })

/** A ledger with one fixed-supply currency, `coins` objects of `amount` the buyer owns, and escrow purchases between two parties. */
export function purchase<L extends LedgerRef>(ledger: L, buyer: Signer, seller: Signer, options: { coins?: number; amount?: bigint; deadlineMs?: bigint; arbiter?: Signer } = {}) {
  const amount = options.amount ?? 100n, salt = sha256(utf8('TEST_USD'))
  const usd = described({ kind: 'fungible', originLogId: ledger.logId,
    originDomainId: ledger.domainId, issuerPrincipalId: buyer.principalId, salt, displayDecimals: 0, supplyPolicy: 'fixed', maxSupply: null,
    policyPredicateRef: null, metadataDigest: sha256(utf8('Test dollars')) })
  const asset: ResourceEntry = { resourceId: usd.resourceId, amount }
  const coins = Array.from({ length: options.coins ?? 1 }, (_, i): VersionedObject => ({ objectId: sha256(utf8('coin ' + i)), version: 0n,
    domainId: ledger.domainId, ownership: owned(buyer), resources: [asset], datum: NO_DATUM, capability: null,
    provenance: { originLogId: ledger.logId, originDomainId: ledger.domainId, createdTxId: sha256(utf8('genesis')) } }))
  return {
    ledger, buyer, seller, usd, coins,
    start: { programs: [escrow], resources: [usd], objects: coins } satisfies Start,
    /** The terms over `documentDigest`, signed by both. */
    agree(documentDigest: Uint8Array) {
      const deal: EscrowAgreement = { buyer: buyer.principalId, seller: seller.principalId, arbiter: options.arbiter?.principalId ?? null, asset,
        deadlineMs: options.deadlineMs ?? 500n, documentDigest }
      return { deal, statement: signEscrowAgreement(ledger, deal, buyer, seller) }
    },
    lock: (coin: Held, { deal, statement }: SignedDeal): IntentPlan => ({ signers: [buyer.principalId], inputs: [{ object: coin }],
      statements: [statement], outputs: [lockEscrow(ledger, deal, statement)] }),
    settle(escrowed: Held, { deal }: SignedDeal, how: 'Release' | 'Refund', by: Signer = buyer): IntentPlan {
      const { input, output } = settleEscrow(escrowed, deal, how)
      return { signers: [by.principalId], inputs: [input], outputs: [output] }
    },
  }
}
export interface SignedDeal { deal: EscrowAgreement; statement: SignedStatement }
export type Purchase = ReturnType<typeof purchase>
