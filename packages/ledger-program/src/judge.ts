import {
  decodeEvidence, decodeFinding, decodeLedgerRules, decodeStepInput, decodeTransaction, encodeTransaction, equalBytes, isStep, rulesHash, sha256, stepEffectId, stepInputHash,
  stepsRoot, toHex, transactionHash, utf8, verifySettlementQC,
  type Bytes32, type Claim, type Evidence, type Finding, type LedgerImport, type LedgerRules, type StepInput, type Transaction,
} from '@chronolog-ledger/core'
import { isMalformedTree } from './imports.js'
import { executeTransition, StateFault, type BatchContext, type LedgerSignatureVerifier, type PredicateRunner, type TransitionResult } from './kernel.js'
import { LEDGER_STATE_FORMAT, LedgerState, ledgerStateRoot, MissingTableNode, objectBytes } from './state.js'
import { refKey, Rejection, requireRule } from './rules.js'
import { decodeNodes, tablesOver, witnessTables } from './witness-tables.js'

/** What running another ledger's rules takes of the host. */
export interface RulesHost {
  readonly verifySignature: LedgerSignatureVerifier
  /** The interpreter with this hash; null when this ledger has another. */
  interpreter(crl: Bytes32): PredicateRunner | null
}
/** How far a step may be dated before the latest one before it: facts can settle late, by the policy of the ledger's log. */
export const STEP_SLACK_MS = 3_600_000n
/** The most a transaction of a checkable ledger may be, with all it reads of the tables: a home has to be handed that, and to run it (Spec 07 §7). */
export const CHECKABLE_BYTES = 512 * 1024
/** The most statement fuel its rules may allow: home runs that within one fact, next to what its own contracts take. */
export const CHECKABLE_FUEL = 4_000_000n

/** When a transaction came, and what its effects are named by. */
export type StepFact = Pick<BatchContext, 'effectiveTimeMs' | 'factId' | 'effectId'>
export type StepResult = { readonly ok: true; readonly result: Extract<TransitionResult, { ok: true }>; readonly root: Bytes32 } | Extract<TransitionResult, { ok: false }>
/**
 * One transaction on a ledger whose rules are `rules`, as that ledger runs it and as any other can: over
 * nodes alone, so many and no more. No finding stands here, since a transaction that rests on one could
 * not be run elsewhere without its evidence, and of `home` nothing is taken that home could not look up.
 */
export function runByRules(rules: LedgerRules, state: LedgerState, t: Transaction, fact: StepFact, host: Pick<RulesHost, 'verifySignature'> & { readonly runner: PredicateRunner; readonly vouches?: BatchContext['vouches'] }): StepResult {
  const left = CHECKABLE_BYTES - encodeTransaction(t).length
  const refused = (code: string): StepResult => ({ ok: false, code, stage: 1, state, fuelUsed: 0n })
  if (left < 0) return refused('bounds:not_checkable')
  if (t.imports.some(({ row, attestation: a }) => row.kind !== 'object' && equalBytes(a.logId, rules.home.logId) && a.domainId === rules.home.domainId)) return refused('import:not_checkable')
  const signers = new Set([t.intent.body.requiredSigners, ...t.statements.map(s => s.core.signers)].flat().map(toHex))
  // Its genesis may not be in a tree yet
  const before = state.fork()
  before.tablesRoot()
  const over = before.on(tablesOver(hash => state.backend.node(hash), left))
  const result = executeTransition(over, t.intent, { ...fact, remainingStatementFuel: rules.maxFuel,
    authority: { authorityCutMs: rules.authorityCutMs, keys: t.keys, revokedPrincipals: new Set(rules.revokedPrincipals.map(toHex)),
      caps: rules.holders.filter(h => signers.has(toHex(h.principalId))).map(h => [h.principalId, utf8(h.role)] as const), programs: rules.programs, sources: rules.sources },
    statements: t.statements, imports: t.imports, verifySignature: host.verifySignature, wasmInterpreter: host.runner, ...(host.vouches ? { vouches: host.vouches } : {}) })
  if (!result.ok) return { ...result, state }
  // What it writes reads nodes too. The ledger's own store writes the same rows once more
  const after = result.state.on(state.backend)
  try {
    const root = ledgerStateRoot(result.state)
    return { ok: true, root, result: { ...result, state: after } }
  } catch (error) {
    if (error instanceof Rejection) return refused(error.code)
    throw error
  }
}

/** Whether what another ledger shows of this one is so. Of an object that has been used up the marker still tells what it said; whatever this ledger cannot tell is not so. */
const isSo = (here: LedgerState) => ({ attestation: a, row }: LedgerImport): boolean => {
  if (!equalBytes(a.logId, here.logId) || a.domainId !== here.domainId) return true
  if (row.kind !== 'object') return false
  const now = here.objects.get(toHex(row.object.objectId)), said = objectBytes(row.object)
  if (now?.version === row.object.version) return equalBytes(objectBytes(now), said)
  const used = here.consumed.get(refKey(row.object))
  return used !== undefined && equalBytes(used.object, sha256(said))
}

const readRules = (evidence: Uint8Array, hash: Bytes32): LedgerRules => {
  const rules = decodeLedgerRules(evidence)
  requireRule(equalBytes(rulesHash(rules), hash), 'finding:other_rules')
  return rules
}
/** `runByRules` as `here` runs it: with its interpreter, and its own word on what it is said to hold. */
export function runHere(rules: LedgerRules, state: LedgerState, t: Transaction, fact: StepFact, here: LedgerState, host: RulesHost): StepResult {
  const runner = host.interpreter(rules.crl)
  requireRule(runner, 'finding:other_interpreter')
  return runByRules(rules, state, t, fact, { verifySignature: host.verifySignature, runner, vouches: isSo(here) })
}
export const runStep = (rules: LedgerRules, state: LedgerState, s: StepInput, here: LedgerState, host: RulesHost): StepResult =>
  runHere(rules, state, decodeTransaction(s.transaction), { effectiveTimeMs: s.atMs, factId: s.factId, effectId: slot => stepEffectId(rules.logId, s, slot) }, here, host)
/** The latest time any step had, after one more. */
export const clockAfter = (clockMs: bigint, s: StepInput) => s.atMs > clockMs ? s.atMs : clockMs
/** Whether a step may come after others the latest of which was at `clockMs`, in a claim. */
export const isTimely = (clockMs: bigint, s: StepInput, claim: Claim) => s.atMs + STEP_SLACK_MS >= clockMs && s.atMs <= claim.throughMs
/** The nodes of a step's bound take little more than that as evidence; whoever sends more wants to keep others busy. */
function stateAt(rules: LedgerRules, root: Bytes32, witness: Uint8Array): LedgerState {
  requireRule(witness.length <= CHECKABLE_BYTES / 4 * 5, 'finding:too_large')
  return new LedgerState(rules.logId, rules.domainId, { format: LEDGER_STATE_FORMAT, tables: 'cas:sha256-' + toHex(root) }, witnessTables(decodeNodes(witness)))
}

function stepHolds(claim: Claim, index: bigint, e: Extract<Evidence, { kind: 'step' }>, here: LedgerState, host: RulesHost): boolean {
  if (!isStep(claim.steps, claim.count, index, { input: stepInputHash(e.input), after: e.after, clockMs: e.clockMs }, e.path)) return false
  if (index === 0n ? e.before !== null : !e.before || !isStep(claim.steps, claim.count, index - 1n, e.before.leaf, e.before.path)) return false
  const from = e.before?.leaf ?? { after: claim.from, clockMs: claim.fromMs }, s = decodeStepInput(e.input)
  if (!isTimely(from.clockMs, s, claim) || e.clockMs !== clockAfter(from.clockMs, s)) return false
  if (index === claim.count - 1n && (!equalBytes(e.after, claim.to) || e.clockMs !== claim.toMs)) return false
  const rules = readRules(e.rules, claim.rules), step = runStep(rules, stateAt(rules, from.after, e.witness), s, here, host)
  return step.ok && equalBytes(step.root, e.after)
}
function holds(f: Finding, e: Evidence, here: LedgerState, host: RulesHost): boolean {
  if (f.kind === 'carried' && e.kind === 'carried') {
    // An answer about it brings it once more, with the rules: one so large that this no longer fits could be held against every post
    if (e.transaction.length > CHECKABLE_BYTES) return false
    const { validFromMs, validUntilMs } = decodeTransaction(e.transaction).intent.body.declaredBounds
    return equalBytes(transactionHash(e.transaction), f.input) && validFromMs === null && validUntilMs === null
  }
  if (f.kind === 'data' && e.kind === 'data')
    return BigInt(e.steps.length) === f.claim.count && equalBytes(stepsRoot(e.steps.map(s => ({ ...s, input: stepInputHash(s.input) }))), f.claim.steps)
  if (f.kind === 'signed' && e.kind === 'signed') {
    const { attestation: a, certificate, committee } = e.certified
    return equalBytes(a.logId, f.log) && equalBytes(sha256(utf8(a.domainId)), f.domain) && equalBytes(a.committeeConfigHash, f.committee) &&
      equalBytes(a.domainStateRoot, f.root) && a.executedThroughMs === f.throughMs && verifySettlementQC(a, certificate, committee, { logId: a.logId, domainId: a.domainId,
        contractHash: a.contractHash, throughMs: a.executedThroughMs, verifySignature: host.verifySignature }).ok
  }
  if (f.kind === 'step' && e.kind === 'step') return stepHolds(f.claim, f.index, e, here, host)
  if (f.kind === 'refused' && e.kind === 'refused') {
    if (!equalBytes(transactionHash(e.transaction), f.input)) return false
    // Only the kernel's own refusal counts: an error, whoever caused it, shows nothing. Effects are named only by what is accepted
    const rules = readRules(e.rules, f.rules), fact = { effectiveTimeMs: f.atMs, factId: f.input, effectId: () => toHex(f.input) }
    return !runHere(rules, stateAt(rules, f.root, e.witness), decodeTransaction(e.transaction), fact, here, host).ok
  }
  return false
}
/** Whether an error comes from malformed bytes somebody sent, and not from this host. */
export const isMalformed = (error: unknown) => error instanceof Rejection || error instanceof StateFault || error instanceof TypeError || error instanceof RangeError || isMalformedTree(error)
/**
 * `BatchContext.findings.holds`: whether a finding holds by its evidence. Whatever is missing or
 * malformed in what someone else sent means no, on every replica alike. A fault of this host's own is none of these and is thrown on.
 */
export const findingHolds = (host: RulesHost) => (finding: Uint8Array, evidence: Uint8Array, here: LedgerState): boolean => {
  try { return holds(decodeFinding(finding), decodeEvidence(evidence), here, host) } catch (error) {
    if (error instanceof MissingTableNode || isMalformed(error)) return false
    throw error
  }
}
