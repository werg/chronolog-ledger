import {
  effectId, effectPayloadDigest, equalBytes, fixedBytes, fromHex, POLICY_SETTLED_EFFECT, toHex,
  type AcceptancePolicy, type Bytes32, type LocalPolicyContext, type OutboxRecord, type PolicyVerdict,
} from '@chronolog-ledger/core'
import { requireRule } from './certificates.js'
import type { LedgerWorkspaceSession } from './workspace.js'

export interface EffectReceipt {
  readonly effectId: string
  readonly payloadDigest: string
  readonly status: 'uncertain' | 'delivered'
}
export type EffectSnapshot = readonly EffectReceipt[]

/** In-memory journal. A synchronous persistence callback must commit atomically before returning. */
export class DurableEffectStore {
  private readonly receipts = new Map<string, EffectReceipt>()
  constructor(snapshot: EffectSnapshot = [], private readonly persist?: (snapshot: EffectSnapshot) => void) {
    for (const receipt of snapshot) {
      const { effectId, payloadDigest, status } = receipt
      requireRule(toHex(fixedBytes(fromHex(effectId))) === effectId &&
        toHex(fixedBytes(fromHex(payloadDigest))) === payloadDigest &&
        (status === 'uncertain' || status === 'delivered') && !this.receipts.has(effectId), 'INVALID_RECEIPT')
      this.receipts.set(effectId, { effectId, payloadDigest, status })
    }
  }
  snapshot(): EffectSnapshot { return structuredClone([...this.receipts.values()]) }
  receipt(id: Bytes32) { return structuredClone(this.receipts.get(toHex(id))) }

  private write(receipt: EffectReceipt) {
    const prior = this.receipts.get(receipt.effectId)
    this.receipts.set(receipt.effectId, receipt)
    try {
      this.persist?.(this.snapshot())
    } catch (error) {
      if (prior) this.receipts.set(prior.effectId, prior)
      else this.receipts.delete(receipt.effectId)
      throw error
    }
  }
  reserve(record: OutboxRecord) {
    const effectId = toHex(record.effectId), payloadDigest = toHex(record.payloadDigest)
    const prior = this.receipts.get(effectId)
    if (prior) {
      requireRule(prior.payloadDigest === payloadDigest, 'EFFECT_ID_CONFLICT')
      return false
    }
    this.write({ effectId, payloadDigest, status: 'uncertain' })
    return true
  }
  /** An uncertain outcome requires confirmation from the sink. It is never blindly retried. */
  confirm(id: Bytes32) {
    const prior = this.receipts.get(toHex(id))
    requireRule(prior, 'EFFECT_NOT_RESERVED')
    this.write({ ...prior, status: 'delivered' })
  }
}

export function MANDATORY_EFFECT_FLOOR(logId: Bytes32, domainId: string, programHash: Bytes32): AcceptancePolicy {
  return { kind: 'allOf', policies: [
    { kind: 'requireSubject', logIds: [logId], domainIds: [domainId], programHashes: [programHash], requireBindingSealed: true },
    { kind: 'requireOrdering', allowedModes: ['settled-sequence'], minStability: 'prefix',
      requireClosedEnvironment: true, allowHalted: false },
    { kind: 'requireComputation', allowed: ['local-replay', 'checkpoint-trusted', 'validity-proven'] },
  ] }
}

export interface DispatcherOptions {
  domainId: string
  store: DurableEffectStore
  handler: (idempotencyKey: string, record: OutboxRecord) => void | Promise<void>
  policy?: AcceptancePolicy
  context?: LocalPolicyContext
  expectedProgramHash?: Bytes32
}

export class LedgerEffectDispatcher {
  private readonly floor: AcceptancePolicy
  private readonly options: DispatcherOptions
  constructor(private readonly workspace: LedgerWorkspaceSession, options: DispatcherOptions) {
    const { domainId, expectedProgramHash } = options
    const { programHash } = workspace.ledgerBinding(domainId)
    this.floor = MANDATORY_EFFECT_FLOOR(workspace.logId, domainId, new Uint8Array(expectedProgramHash ?? programHash))
    this.options = { ...options }
  }

  async poll(): Promise<{ verdict: PolicyVerdict; dispatched: string[] }> {
    const { domainId, store, handler, policy, context } = this.options
    const dispatched: string[] = []
    const view = this.workspace.readView()
    // Each policy recurses under its own root. The effects subject constraint is local to the
    // ledger, while the authority dependency must independently satisfy POLICY_SETTLED_EFFECT.
    const authorize = (snapshot: typeof view) => {
      for (const rule of [this.floor, POLICY_SETTLED_EFFECT, policy]) {
        if (!rule) continue
        const verdict = snapshot.satisfiesDomain(domainId, rule, context)
        if (verdict.status !== 'accepted') return verdict
      }
      return { status: 'accepted', unmetObligations: [] } as const
    }
    const verdict = authorize(view)
    if (verdict.status !== 'accepted') return { verdict, dispatched }
    for (const record of view.outbox(domainId)) {
      if (dispatched.length) {
        const current = authorize(this.workspace.readView())
        if (current.status !== 'accepted') return { verdict: current, dispatched }
      }
      requireRule(record.domainId === domainId && equalBytes(record.logId, this.workspace.logId) &&
        equalBytes(record.effectId, effectId(record.txId, 0)) &&
        equalBytes(record.payloadDigest, effectPayloadDigest(record.payload)), 'OUTBOX_BINDING_MISMATCH')
      if (!store.reserve(record)) continue
      const key = toHex(record.effectId)
      await handler(key, structuredClone(record))
      store.confirm(record.effectId)
      dispatched.push(key)
    }
    return { verdict, dispatched }
  }
}
