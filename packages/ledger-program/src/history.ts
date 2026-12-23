import {
  decodeStepInput, encodeLedgerRules, encodeStepInput, encodeTransaction, equalBytes, rulesHash, stepInputHash, stepPath, stepsRoot, transactionHash,
  type Bytes32, type Claim, type Evidence, type Finding, type LedgerRules, type StepInput, type StepLeaf, type Transaction,
} from '@chronolog-ledger/core'
import { clockAfter, isMalformed, isTimely, runHere, runStep, type RulesHost } from './judge.js'
import type { TransitionResult } from './kernel.js'
import { recordReads } from './node-tables.js'
import { ledgerStateRoot, LedgerState } from './state.js'
import { encodeNodes } from './witness-tables.js'

/** A step as those who hold a ledger's history have it, and as `Data` shows it. */
export interface HeldStep { readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: bigint }
/** A finding with what shows it. */
export interface ShownFinding { readonly finding: Finding; readonly evidence: Evidence }
export const stepLeaf = (s: HeldStep): StepLeaf => ({ ...s, input: stepInputHash(s.input) })

/**
 * The history of a checkable ledger (Spec 07) from a state somebody trusts, such as a vault's tip:
 * what a member keeps to post states of it, to answer questions about them, and to see through a false
 * one. `here` is the ledger with the vault, which looks after its own objects.
 */
export class History {
  /** The state after each step; the first is the one before any. */
  readonly states: LedgerState[]
  readonly steps: HeldStep[] = []
  constructor(readonly rules: LedgerRules, start: LedgerState, readonly startMs: bigint, private readonly host: RulesHost, private readonly here: () => LedgerState) {
    ledgerStateRoot(start)
    this.states = [start]
  }
  /** The latest time any of the first `n` steps had. */
  clock(n = this.steps.length): bigint { return n === 0 ? this.startMs : this.steps[n - 1]!.clockMs }
  get state(): LedgerState { return this.states.at(-1)! }
  /** Run one more transaction; it is a step if the rules accept it. */
  add(t: Transaction, fact: Omit<StepInput, 'transaction'>): TransitionResult {
    const input: StepInput = { ...fact, transaction: encodeTransaction(t) }, step = runStep(this.rules, this.state, input, this.here(), this.host)
    if (!step.ok) return step
    this.steps.push({ input: encodeStepInput(input), after: step.root, clockMs: clockAfter(this.clock(), input) })
    this.states.push(step.result.state)
    return step.result
  }
  /** That the steps from number `first` up to `end` lead where they do. */
  claim(first: number, end: number, throughMs: bigint): Claim {
    return { rules: rulesHash(this.rules), from: ledgerStateRoot(this.states[first]!), fromMs: this.clock(first), to: ledgerStateRoot(this.states[end]!), toMs: this.clock(end), throughMs, count: BigInt(end - first),
      steps: stepsRoot(this.steps.slice(first, end).map(stepLeaf)) }
  }
  /** The place of the state a claim starts from. */
  private base(claim: Claim): number {
    const first = this.states.findIndex(s => equalBytes(ledgerStateRoot(s), claim.from))
    if (first < 0 || first + Number(claim.count) >= this.states.length) throw new TypeError('history: not from a state it holds')
    return first
  }
  private of(claim: Claim) { const first = this.base(claim); return this.steps.slice(first, first + Number(claim.count)) }
  /** Answer a question about step `index`. */
  showStep(claim: Claim, index: number): ShownFinding {
    const steps = this.of(claim), leaves = steps.map(stepLeaf), step = steps[index]!, before = this.states[this.base(claim) + index]!
    const nodes = recordReads(before, tables => { runStep(this.rules, tables, decodeStepInput(step.input), this.here(), this.host) })
    return { finding: { kind: 'step', claim, index: BigInt(index) }, evidence: { kind: 'step', rules: encodeLedgerRules(this.rules), ...step, path: stepPath(leaves, index),
      before: index === 0 ? null : { leaf: leaves[index - 1]!, path: stepPath(leaves, index - 1) }, witness: encodeNodes(nodes) } }
  }
  showData(claim: Claim): ShownFinding {
    return { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps: this.of(claim) } }
  }
  /** That the state a claim leads to refuses a transaction, since it was carried out or never could be. */
  showRefused(claim: Claim, t: Transaction): ShownFinding {
    const transaction = encodeTransaction(t), input = transactionHash(transaction), at = this.states[this.base(claim) + Number(claim.count)]!
    const fact = { effectiveTimeMs: claim.throughMs, factId: input, effectId: () => '00'.repeat(32) }
    const nodes = recordReads(at, tables => { runHere(this.rules, tables, t, fact, this.here(), this.host) })
    return { finding: { kind: 'refused', rules: claim.rules, root: claim.to, atMs: claim.throughMs, input }, evidence: { kind: 'refused', rules: encodeLedgerRules(this.rules), transaction, witness: encodeNodes(nodes) } }
  }
}

/**
 * What is wrong with a claim that starts from `start`, given the steps it was shown with: the number of
 * the first that does not follow the rules, which nobody can show, or null when all do.
 */
export function firstFalseStep(rules: LedgerRules, start: LedgerState, claim: Claim, steps: readonly HeldStep[], here: LedgerState, host: RulesHost): number | null {
  let state = start, clockMs = claim.fromMs
  for (const [i, { input, after, clockMs: next }] of steps.entries()) {
    try {
      const s = decodeStepInput(input), step = isTimely(clockMs, s, claim) ? runStep(rules, state, s, here, host) : null
      if (!step?.ok || !equalBytes(step.root, after) || next !== clockAfter(clockMs, s) || (i === steps.length - 1 && (!equalBytes(after, claim.to) || next !== claim.toMs))) return i
      state = step.result.state
      clockMs = next
    } catch (error) {
      // Tables of one's own that lack a node say nothing about the step
      if (!isMalformed(error)) throw error
      return i
    }
  }
  return null
}
