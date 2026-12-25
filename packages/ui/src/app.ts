/** What is made of an app in Lean (`Ui.App`) and its rules (`Ui.Rules`): a module for the page's Worker, and the reducer of its topic. */
import { translate, typeOf, type Form, type Forms, type Lean, type Term } from './translate.js'

/** The parts of one component on the screen, as a tab gets them. `inside`: the places of what lies in it, in order. */
export interface Node { readonly is: string; readonly props: unknown; readonly inside: readonly string[] }

export interface AppMade {
  /** An ES module (`Lean`) for `provedApp`. */
  readonly device: string
  /** The source of the reducer, whole. Null for an app over a program of another kind (`Ui.Signed`). */
  readonly reducer: string | null
  readonly forms: Forms
  /** The components that the app has, by their names in the catalogue. */
  readonly components: readonly string[]
}
const CATALOGUE = 'Ui.'

const TYPES = ['Ui.App', 'Ui.World', 'Ui.Rules', 'Ui.Signed', 'Ui.Known', 'Ui.View', 'Ui.Component', 'Ui.Tx', 'Option', 'Prod', 'Except']
/** By what names an app is known in Lean: those of its module. A log fixes `rules` and `promise`, and a release has `app` and the proof that it `keeps` them. */
export const namesOf = (module: string) => ({ app: `${module}.app`, rules: `${module}.rules`, promise: `${module}.promise`, keeps: `${module}.keeps` })
/** What of it a program has to hold (`lean-program`), the app first. */
export const programOf = (module: string): readonly string[] => { const { app, rules } = namesOf(module); return [app, rules, ...TYPES, 'Ui.App.Happens', 'Ui.World.State', 'Ui.World.Command', 'Ui.Rules.toWorld', 'Ui.Signed.toWorld', 'Ui.Component.Props', 'Ui.Component.Event'] }

/** `text`: what `lean-program` gave for the app of this module. `quick`: see `translate`. */
export function makeApp(text: string, module: string, { quick = true }: { readonly quick?: boolean } = {}): AppMade {
  const { app, rules } = namesOf(module), kind = typeOf(text, rules)
  if (kind !== 'Ui.Rules' && kind !== 'Ui.Signed') throw new Error(`${rules} is neither Ui.Rules nor Ui.Signed`)
  const signs = kind === 'Ui.Signed', world: Term = [`${kind}.toWorld`, rules], forms: Record<string, Term> = { state: ['Ui.World.State', world], command: ['Ui.World.Command', world] }
  const { code, forms: all, parts } = translate(text, {
    roots: signs ? [app, rules] : [app], types: TYPES,
    forms: { ...forms, happens: ['Ui.App.Happens', world, app] }, parts: PARTS,
  }, { quick })
  const missing = [...new Set([...code.matchAll(/new Error\("([^"]+) can't be computed"\)/gu)].map(m => m[1]))]
  if (missing.length > 0) throw new Error(`What the app does rests on what can't be computed: ${missing.join(', ')}. Some of Lean's own functions do, such as String.toNat?`)
  const own = parts.filter(p => !p.startsWith(CATALOGUE))
  if (own.length > 0) throw new Error(`An app is made of the catalogue's components. ${own.join(', ')} isn't one`)
  return {
    device: `${code}export const app = ${JSON.stringify(app)}, signed = ${JSON.stringify(signs ? rules : null)};\n`, forms: all, components: parts.map(p => p.slice(CATALOGUE.length)),
    reducer: signs ? null : reducerOf(translate(text, { roots: [rules], types: ['Ui.Rules', 'Ui.Tx', 'Except'], forms }, { quick }).code, rules),
  }
}
/** The module of an app, as the Worker has it. */
export type AppModule = Lean & { readonly app: string; /** The name of what gives a command's bytes (`Ui.Signed`), or null where the app's topic takes the command itself. */ readonly signed: string | null }

const reducerOf = (code: string, rules: string) => `${code.replace(/^export /gmu, '')}
const [, , start, apply] = read('Ui.Rules', roots[${JSON.stringify(rules)}]);
export default {
  reduce(state, tx) {
    let command;
    try { command = into('command', tx.payload); } catch { return { ok: false, code: 'app:not_a_command' }; }
    const [is, x] = read('Except', call(apply, state === null ? start : into('state', state), make('Ui.Tx', 'mk', tx.author, tx.account ?? tx.author, tx.opId, BigInt(tx.authorTimestampMs)), command));
    return is === 'ok' ? { ok: true, state: out('state', x) } : { ok: false, code: 'app:refused', detail: now(x) };
  },
  query(state) { return state === null ? out('state', start) : state; },
};
`

const PARTS = { type: 'Ui.Component', forms: { props: 'Ui.Component.Props', event: 'Ui.Component.Event' } }
/** The whole catalogue, of a program with all of it (`ui lists`). */
const catalogue = (text: string) => translate(text, { roots: [], types: ['Ui.Component', 'Option'], parts: { ...PARTS, all: true } })
/** What each component is given and says. */
export const catalogueOf = (text: string): Forms => catalogue(text).forms
/** The descriptions themselves, to hold components to (test/parts.ts). */
export const catalogueModule = (text: string): string => catalogue(text).code

/** TypeScript for these, by which components are held to what Lean says of them. */
export function typesOf({ kinds, named }: Forms): string {
  const id = (name: string) => name.replace(/^Ui\./u, '').replace(/[^A-Za-z0-9]+/gu, '_').replace(/_$/u, '')
  const write = (f: Form): string => (typeof f === 'string' ? { nat: 'Num', int: 'Num', text: 'string', bool: 'boolean', bytes: 'string' }[f]
    : 'list' in f ? `readonly ${/ /u.test(write(f.list)) ? `(${write(f.list)})` : write(f.list)}[]` : 'maybe' in f ? `${write(f.maybe)} | null` : 'pair' in f ? `readonly [${f.pair.map(write).join(', ')}]` : id(f.kind))
  const types = Object.entries(kinds).map(([name, k]) => ('fields' in k ? `export interface ${id(name)} { ${k.fields.map(([n, f]) => `readonly ${n}: ${write(f)}`).join('; ')} }`
    : `export type ${id(name)} = ${k.cases.map(([n, fs]) => (k.plain ? `'${n}'` : `readonly ['${n}'${fs.map(f => `, ${write(f)}`).join('')}]`)).join(' | ') || 'never'}`))
  const parts = [...new Set(Object.keys(named).map(n => n.slice(0, n.lastIndexOf('.'))))]
  return `// Made by packages/ui/scripts/ui.ts (lists) of formal/ui/Ui/Catalogue.lean\n\n/** A number, or its digits where a number isn't exact any more. */\nexport type Num = number | string\n${types.join('\n')}
/** What each component is given, and what it can say. */\nexport interface Catalogue {\n${parts.map(p => `  readonly ${id(p)}: { readonly props: ${write(named[`${p}.props`]!)}; readonly event: ${write(named[`${p}.event`]!)} }`).join('\n')}\n}\n`
}
