/** What is made of an app in Lean (`Ui.App`): a module for the page's Worker, and the reducer of its topic. */
import { translate, type Form, type Forms, type Lean, type Term } from './translate.js'

/** The parts of one component on the screen, as a tab gets them. `inside`: the places of what lies in it, in order. */
export interface Node { readonly is: string; readonly props: unknown; readonly inside: readonly string[] }

export interface AppMade {
  /** An ES module (`Lean`) for `provedApp`. */
  readonly device: string
  /** The source of the reducer, whole. */
  readonly reducer: string
  readonly forms: Forms
  /** The components that the app has, by their names in the catalogue. */
  readonly components: readonly string[]
}
const CATALOGUE = 'Ui.'

/** `app`: its name in Lean. `rules`: the name of its rules. */
export function makeApp(text: string, app: string, rules: string): AppMade {
  const forms: Record<string, Term> = { state: ['Ui.Rules.State', rules], command: ['Ui.Rules.Command', rules] }
  const { code, forms: all, parts } = translate(text, {
    roots: [app], types: ['Ui.App', 'Ui.Rules', 'Ui.Known', 'Ui.View', 'Ui.Component', 'Option', 'Prod'],
    forms: { ...forms, happens: ['Ui.App.Happens', app] }, parts: { type: 'Ui.Component', forms: { props: 'Ui.Component.Props', event: 'Ui.Component.Event' } },
  })
  const own = parts.filter(p => !p.startsWith(CATALOGUE))
  if (own.length > 0) throw new Error(`An app is made of the catalogue's components. ${own.join(', ')} isn't one`)
  const ruled = translate(text, { roots: [rules], types: ['Ui.Rules', 'Ui.Tx', 'Except'], forms })
  return { device: `${code}export const app = ${JSON.stringify(app)};\n`, reducer: reducerOf(ruled.code, rules), forms: all, components: parts.map(p => p.slice(CATALOGUE.length)) }
}
/** The module of an app, as the Worker has it. */
export type AppModule = Lean & { readonly app: string }

const reducerOf = (code: string, rules: string) => `${code.replace(/^export /gmu, '')}
const [, , , start, apply] = read('Ui.Rules', roots[${JSON.stringify(rules)}]);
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

/** The whole catalogue: what each of its components is given and says. */
export function catalogueOf(text: string): Forms {
  const names = [...text.matchAll(/^\{"def":.*"name":(\d+),/gmu)].map(m => m[1]!), called = new Map([...text.matchAll(/^\{"in":(\d+),"str":\{"pre":(\d+),"str":"([^"]*)"\}\}/gmu)].map(m => [m[1]!, [m[2]!, m[3]!] as const]))
  const roots = names.flatMap(n => { const [pre, last] = called.get(n) ?? ['', '']; return called.get(pre)?.[1] === 'Ui' && called.get(pre)![0] === '0' ? [`Ui.${last}`] : [] })
  return translate(text, { roots, types: [], parts: { type: 'Ui.Component', forms: { props: 'Ui.Component.Props', event: 'Ui.Component.Event' } } }).forms
}

/** TypeScript for these, by which components are held to what Lean says of them. */
export function typesOf({ kinds, named }: Forms): string {
  const id = (name: string) => name.replace(/^Ui\./u, '').replace(/[^A-Za-z0-9]+/gu, '_').replace(/_$/u, '')
  const write = (f: Form): string => (typeof f === 'string' ? { nat: 'Num', int: 'Num', text: 'string', bool: 'boolean', bytes: 'string' }[f]
    : 'list' in f ? `readonly ${/ /u.test(write(f.list)) ? `(${write(f.list)})` : write(f.list)}[]` : 'maybe' in f ? `${write(f.maybe)} | null` : 'pair' in f ? `readonly [${f.pair.map(write).join(', ')}]` : id(f.kind))
  const types = Object.entries(kinds).map(([name, k]) => ('fields' in k ? `export interface ${id(name)} { ${k.fields.map(([n, f]) => `readonly ${n}: ${write(f)}`).join('; ')} }`
    : `export type ${id(name)} = ${k.cases.map(([n, fs]) => (k.plain ? `'${n}'` : `readonly ['${n}'${fs.map(f => `, ${write(f)}`).join('')}]`)).join(' | ') || 'never'}`))
  const parts = [...new Set(Object.keys(named).map(n => n.slice(0, n.lastIndexOf('.'))))]
  return `// Made by packages/ui/scripts/catalogue.ts of formal/ui/Ui/Catalogue.lean\n\n/** A number, or its digits where a number isn't exact any more. */\nexport type Num = number | string\n${types.join('\n')}
/** What each component is given, and what it can say. */\nexport interface Catalogue {\n${parts.map(p => `  readonly ${id(p)}: { readonly props: ${write(named[`${p}.props`]!)}; readonly event: ${write(named[`${p}.event`]!)} }`).join('\n')}\n}\n`
}
