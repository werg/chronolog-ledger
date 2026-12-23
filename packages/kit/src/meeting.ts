import { encodeFinding, equalBytes, importIdOf, statementDigest, toHex, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { executeTransition, findingHolds, type LedgerState } from '@chronolog-ledger/ledger-program'
import { buildIntent, carriedBy, type Drawn, type IntentPlan } from './intent.js'
import type { Program } from '@chronolog-ledger/crl-ref'
import { TEST_HOST, type TestLedger } from './testing.js'

/**
 * For tests: two things people may do, done in one transition. A guard judges one input or output, but
 * sees all the others; where it leaves something to another guard, or counts what that one counts too,
 * a transition that does both shows it. So the tests here take every pair of moves, honest or not, and
 * look at what an accepted one did with rules of their own, not with the guards'.
 */

const unite = <T>(a: readonly T[] = [], b: readonly T[] = [], key: (x: T) => string) => [...a, ...b.filter(y => !a.some(x => key(x) === key(y)))]
const idOf = (o: ObjectRef) => toHex(o.objectId)
/**
 * `a` and `b` at once. Where both use up the same object, what comes of it can be as `a` has it, as `b`
 * does, or, if nothing contradicts, both.
 */
export function merged(a: IntentPlan, b: IntentPlan): IntentPlan[] {
  const inputs = unite(a.inputs, b.inputs, x => idOf(x.object)), draws = new Map<string, Drawn>(), has = (p: IntentPlan, id: string) => !!p.inputs?.some(x => idOf(x.object) === id)
  for (const w of [...a.withdrawals ?? [], ...b.withdrawals ?? []]) {
    const k = toHex(w.principalId) + toHex(w.resourceId)
    draws.set(k, { ...w, amount: w.amount + (draws.get(k)?.amount ?? 0n) })
  }
  const plan: IntentPlan = { signers: unite(a.signers, b.signers, toHex), inputs, withdrawals: [...draws.values()],
    refs: unite(a.refs, b.refs, idOf).filter(r => !inputs.some(x => equalBytes(x.object.objectId, r.objectId))),
    findings: unite(a.findings, b.findings, x => toHex(encodeFinding(x.finding))), statements: unite(a.statements, b.statements, x => toHex(statementDigest(x.core))),
    imports: unite(a.imports, b.imports, x => toHex(importIdOf(x.from))) }
  const all = (p: IntentPlan) => p.outputs ?? [], own = (p: IntentPlan) => all(p).filter(o => ![o.successorOf, o.allocatedTo].some(x => x && has(a, idOf(x)) && has(b, idOf(x))))
  const shared = own(a).length < all(a).length || own(b).length < all(b).length
  return (shared ? [[...all(a), ...own(b)], [...own(a), ...all(b)], [...all(a), ...all(b)]] : [[...all(a), ...all(b)]]).map(outputs => ({ ...plan, outputs }))
}

/**
 * After the pairs, three or four moves at once are drawn at random, for so long at each time. To look longer:
 * MEETING_MS=600000 MEETING_SEED=7 npx vitest run packages/kit/src/checked-meeting.test.ts
 */
export const SEED = Number(process.env.MEETING_SEED ?? 1), MS = Number(process.env.MEETING_MS ?? 1000)
let drawn = SEED
/** mulberry32. A plain linear congruential generator repeats itself in ways that miss whole kinds of combinations. */
export const below = (n: number) => {
  drawn = (drawn + 0x6d2b79f5) | 0
  let x = Math.imul(drawn ^ (drawn >>> 15), 1 | drawn)
  x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x
  return Math.floor(((x ^ (x >>> 14)) >>> 0) / 2 ** 32 * n)
}
/** The ids of what is made decide in which order guards are asked: with these drawn too, a seed says it all. For `crypto.getRandomValues`. */
export const drawnBytes: Crypto['getRandomValues'] = xs => { const b = xs as unknown as Uint8Array; for (let i = 0; i < b.length; i++) b[i] = below(256); return xs }
/** Three moves, now and then four, each with something to do with one before it: every way to do them at once. */
export function several<T extends { readonly name: string; readonly plan: IntentPlan }>(all: readonly T[], meet: (a: T, b: T) => boolean): { readonly name: string; readonly plans: readonly IntentPlan[] } {
  const at = [all[below(all.length)]!]
  for (const n = 3 + Number(below(4) === 0); at.length < n;) {
    const next = all.filter(b => !at.includes(b) && at.some(a => meet(a, b)))
    if (!next.length) return { name: '', plans: [] }
    at.push(next[below(next.length)]!)
  }
  return { name: at.map(a => a.name).join(' + '), plans: at.slice(1).reduce((plans, b) => plans.flatMap(a => merged(a, b.plan)), [at[0]!.plan]) }
}

/** Runs plans by the thousand: whoever a plan names has signed it, and what was found once is not looked for again. */
export function trying(ledger: TestLedger) {
  const host = { ...TEST_HOST, verifySignature: () => true }, holds = findingHolds(host), seen = new Map<string, boolean>()
  // Decoded and checked once: a table hands out a copy each time
  const programs = new Map<string, Program | undefined>(), table = { has: (k: string) => ledger.state.programs.has(k), get(k: string) { if (!programs.has(k)) programs.set(k, ledger.state.programs.get(k)); return programs.get(k) } }
  let count = 0
  return (plan: IntentPlan): { readonly code: string; readonly state: LedgerState; readonly outputs: readonly VersionedObject[] } => {
    const commandId = new Uint8Array(32)
    new DataView(commandId.buffer).setUint32(0, ++count)
    let intent
    try { intent = buildIntent(ledger.ref, { ...plan, commandId }) } catch (error) { return { code: String(error), state: ledger.state, outputs: [] } }
    const state = Object.create(ledger.state, { programs: { value: table } }) as LedgerState
    const signed = { body: intent, signatures: intent.requiredSigners.map(() => new Uint8Array(3309)) }
    const r = executeTransition(state, signed, ledger.context(signed, carriedBy(ledger.ref, plan), { verifySignature: () => true,
      findings: { evidence: carriedBy(ledger.ref, plan).evidence, holds: (finding, evidence, state) => {
        const k = toHex(finding) + evidence.length
        if (!seen.has(k)) seen.set(k, holds(finding, evidence, state))
        return seen.get(k)!
      } } }))
    return r.ok ? { code: 'accepted', state: r.state, outputs: r.outputs } : { code: r.code, state: ledger.state, outputs: [] }
  }
}
