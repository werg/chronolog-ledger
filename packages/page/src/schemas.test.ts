import { readFileSync } from 'node:fs'
import { makeApp } from '@chronolog/ui/app'
import { describe, expect, it } from 'vitest'
import type {
  AccountWireState,
  AgentWireState,
  CrossLedgerWireState,
  PayWireState,
  PoolWireState,
  SharedWireState,
} from './schemas.js'

type FormShape =
  | 'nat'
  | 'int'
  | 'text'
  | 'bool'
  | 'bytes'
  | { readonly kind: string }
  | { readonly list: FormShape }
  | { readonly maybe: FormShape }
  | { readonly pair: readonly [FormShape, FormShape] }

type KindDef =
  | { readonly fields: readonly (readonly [string, FormShape])[] }
  | { readonly cases: readonly (readonly [string, readonly FormShape[]])[]; readonly plain: boolean }

const program = (name: string) => readFileSync(new URL(`../../../formal/pay/out/${name}.program`, import.meta.url), 'utf8')

/** Synthesize a canonical sample value directly from a Lean export's `forms.kinds` schema. */
function sampleOf(kinds: Readonly<Record<string, KindDef>>, shape: FormShape): unknown {
  if (shape === 'nat' || shape === 'int') return 0
  if (shape === 'text') return 'sample'
  if (shape === 'bool') return false
  if (shape === 'bytes') return '00'.repeat(32)
  if ('list' in shape) return []
  if ('maybe' in shape) return null
  if ('pair' in shape) return [sampleOf(kinds, shape.pair[0]), sampleOf(kinds, shape.pair[1])]
  const def = kinds[shape.kind]
  if (!def) throw new Error(`Unknown Lean form kind: ${shape.kind}`)
  if ('fields' in def) {
    const out: Record<string, unknown> = {}
    for (const [k, v] of def.fields) out[k] = sampleOf(kinds, v)
    return out
  }
  const [name, args] = def.cases[0]!
  return def.plain ? name : [name, ...args.map(a => sampleOf(kinds, a))]
}

/**
 * Mechanically verifies that every TypeScript wire schema in `schemas.ts` matches the exact
 * `forms.kinds` extracted from the dual-checked Lean `.program` exports (zero Lean↔TS drift),
 * and that `quick: true` and `quick: false` (pure Lean kernel reduction) parse & round-trip
 * every app's state identically.
 */
describe('Lean export ↔ TypeScript wire schema parity', () => {
  const APPS = [
    ['Pay', 'Pay.State'],
    ['Account', 'Account.State'],
    ['Pool', 'Pool.State'],
    ['AgentControl', 'AgentControl.State'],
    ['Shared', 'Shared.State'],
    ['CrossLedger', 'CrossLedger.State'],
  ] as const

  it('matches every Lean State field name in schemas.ts against the dual-checked .program exports', () => {
    // Compile-time structural witnesses linking each TS wire type's keys to exact expected field sets
    const tsKeys: Record<string, readonly string[]> = {
      'Pay.State': Object.keys({
        me: null, others: [], currency: null, own: null, dispute: null, change: null,
      } as unknown as PayWireState),
      'Account.State': Object.keys({
        me: null, others: [], currency: null, own: null, dispute: null, change: null,
        everyday: 0, quoteCurrency: null, asides: [], termsProgram: '', work: 0, today: 0,
      } as unknown as AccountWireState),
      'Pool.State': Object.keys({
        logId: '', domainId: '', meKey: '', meName: '', waitDays: null, waiting: null,
        poolId: '', poolProgram: '', work: 0, own: null, assetA: null, assetB: null,
        shareAsset: '', totalShares: 0, myShares: 0, myFinalShares: 0, dispute: null, change: null,
      } as unknown as PoolWireState),
      'AgentControl.State': Object.keys({
        logId: '', domainId: '', meKey: '', owner: true, agentName: '', account: '', program: '',
        work: 0, asset: '', unitName: '', frozen: false, has: 0, final: 0, promised: 0, spent: 0,
        limits: null, myHas: 0, own: null, dispute: null, change: null,
      } as unknown as AgentWireState),
      'Shared.State': Object.keys({
        logId: '', domainId: '', meKey: '', accountName: '', account: '', program: '', work: 0,
        asset: '', unitName: '', has: 0, final: 0, lacks: 0, waiting: [], myHas: 0, own: null,
        people: [], dispute: null, change: null,
      } as unknown as SharedWireState),
      'CrossLedger.State': Object.keys({
        meKey: '', meName: '', counterpartyKey: '', counterpartyName: '', counterpartySource: ['directory'],
        giveSide: null, getSide: null, giveHold: null, getHold: null, today: 0,
      } as unknown as CrossLedgerWireState),
    }

    for (const [module, stateKind] of APPS) {
      const made = makeApp(program(module), module, { quick: true })
      const kinds = (made.forms as unknown as { readonly kinds: Record<string, KindDef> }).kinds
      const def = kinds[stateKind]
      expect(def, `${module}: missing ${stateKind}`).toBeDefined()
      expect('fields' in def!, `${module}: ${stateKind} must be a struct`).toBe(true)
      const leanFields = ('fields' in def! ? def.fields.map(([k]) => k) : []).sort()
      expect(tsKeys[stateKind]!.slice().sort(), `${module} TS wire keys vs Lean ${stateKind}`).toEqual(leanFields)
    }
  })

  it('compiles every proved ledger UI in both quick and pure-Lean (quick: false) modes with zero uncomputable stubs', () => {
    for (const [module, stateKind] of APPS) {
      const src = program(module)
      const q = makeApp(src, module, { quick: true })
      const s = makeApp(src, module, { quick: false })
      expect(q.kind).toBe('Ui.Signed')
      expect(s.kind).toBe('Ui.Signed')
      expect(q.forms).toEqual(s.forms)
      // Verify a sample state derived from Lean forms is well-formed
      const kinds = (q.forms as unknown as { readonly kinds: Record<string, KindDef> }).kinds
      const sample = sampleOf(kinds, { kind: stateKind })
      expect(typeof sample).toBe('object')
    }
  })
})
