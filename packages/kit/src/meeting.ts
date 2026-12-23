import { encodeFinding, equalBytes, importIdOf, onceId, statementDigest, toHex, type ObjectRef, type Transaction, type VersionedObject } from '@chronolog-ledger/core'
import { verifying, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { accountOf } from './accounts.js'
import { buildIntent, carriedBy, keysOf, type IntentPlan } from './intent.js'
import type { TestLedger } from './testing.js'

/**
 * For tests: two things people may do, done in one transition. A guard judges one input or output, but
 * sees all the others; where it leaves something to another guard, or counts what that one counts too,
 * a transition that does both shows it. So the tests here take every pair of moves, honest or not, and
 * look at what an accepted one did with rules of their own, not with the guards'.
 */

const unite = <T>(a: readonly T[] = [], b: readonly T[] = [], key: (x: T) => string) => [...a, ...b.filter(y => !a.some(x => key(x) === key(y)))]
const idOf = (o: ObjectRef) => toHex(o.objectId)
/**
 * `a` and `b` at once. Where both use up the same object, what comes of it and what it gives can be as `a` has it, as `b`
 * does, or, if nothing contradicts, both.
 */
export function merged(a: IntentPlan, b: IntentPlan): IntentPlan[] {
  const inputs = unite(a.inputs, b.inputs, x => idOf(x.object)), has = (p: IntentPlan, id: string) => !!p.inputs?.some(x => idOf(x.object) === id)
  const shared = inputs.map(x => x.object).filter(o => has(a, idOf(o)) && has(b, idOf(o))), ofShared = (who: Uint8Array) => shared.some(o => equalBytes(accountOf(o), who))
  type Part = { outputs: readonly number[]; takes: readonly number[] }
  const all = (p: IntentPlan): Part => ({ outputs: [...(p.outputs ?? []).keys()], takes: [...(p.takes ?? []).keys()] })
  const own = (p: IntentPlan): Part => ({ outputs: all(p).outputs.filter(i => { const o = p.outputs![i]!.successorOf; return !(o && shared.some(x => idOf(x) === idOf(o))) }),
    takes: all(p).takes.filter(i => { const { from } = p.takes![i]!; return !('owner' in from && ofShared(from.owner)) }) })
  const size = (p: Part) => p.outputs.length + p.takes.length
  /** What a plan says by the places of its takes and outputs, with those that are left out gone. */
  const placed = (p: IntentPlan, keep: Part, outputsBefore: number, takesBefore: number): IntentPlan => {
    const take = (i: number) => keep.takes.indexOf(i) + takesBefore, output = (i: number) => keep.outputs.indexOf(i) + outputsBefore
    const judging = <T extends object>(to: T): T => ('take' in to ? { take: take(to.take as number) } : 'supply' in to ? { supply: take(to.supply as number) } : to) as T
    const stays = (to: object) => !('take' in to || 'supply' in to) || keep.takes.includes(('take' in to ? to.take : (to as { supply: number }).supply) as number)
    return { ...p, outputs: keep.outputs.map(i => p.outputs![i]!), takes: keep.takes.map(i => { const t = p.takes![i]!; return 'output' in t.to ? { ...t, to: { output: output(t.to.output) } } : t }),
      imports: (p.imports ?? []).filter(x => stays(x.to)).map(x => ({ ...x, to: judging(x.to) })), uses: (p.uses ?? []).filter(u => stays(u.act)).map(u => ({ ...u, act: judging(u.act) })) }
  }
  return (size(own(a)) < size(all(a)) || size(own(b)) < size(all(b)) ? [[all(a), own(b)], [own(a), all(b)], [all(a), all(b)]] as const : [[all(a), all(b)]] as const).map(([x, y]) => {
    const p = placed(a, x, 0, 0), q = placed(b, y, x.outputs.length, x.takes.length)
    return { signers: unite(a.signers, b.signers, toHex), inputs, outputs: [...p.outputs!, ...q.outputs!], takes: [...p.takes!, ...q.takes!], uses: [...p.uses!, ...q.uses!],
      guards: unite(a.guards, b.guards, toHex), refs: unite(a.refs, b.refs, idOf).filter(r => !inputs.some(x => equalBytes(x.object.objectId, r.objectId))),
      findings: unite(a.findings, b.findings, x => toHex(encodeFinding(x.finding))), statements: unite(a.statements, b.statements, x => toHex(statementDigest(x.core))),
      imports: unite(p.imports, q.imports, x => toHex(importIdOf(x.from))) }
  })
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

/** Runs plans by the thousand: whoever a plan names has signed it. A state that `run` leaves goes with the next plan, unless somebody `keep`s it. */
export function trying(ledger: TestLedger) {
  let count = 0, last: LedgerState | null = null
  const run = (plan: IntentPlan): { readonly code: string; readonly state: LedgerState; readonly outputs: readonly VersionedObject[] } => {
    last?.drop()
    last = null
    const { ref } = ledger, secret = new Uint8Array(28)
    new DataView(secret.buffer).setUint32(0, ++count)
    let transaction: Transaction, evidence: readonly Uint8Array[]
    try {
      const body = buildIntent(ref, { ...plan, once: { id: onceId(null, secret) } }), { evidence: shown, ...carried } = carriedBy(ref, plan)
      transaction = { intent: { body, signatures: body.requiredSigners.map(() => new Uint8Array(3309)) }, keys: keysOf(body, carried.statements, ledger.signers), ...carried }
      evidence = shown
    } catch (error) { return { code: String(error), state: ledger.state, outputs: [] } }
    const r = verifying(() => true, () => ledger.run(transaction, evidence))
    if (r.ok) last = r.state
    return r
  }
  return Object.assign(run, { keep(): void { last = null } })
}
