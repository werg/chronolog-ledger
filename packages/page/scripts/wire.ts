/** What an app's Worker tells its program and hears from it, as TypeScript types worked out from the programs themselves (`src/schemas.ts`). */
import { makeApp } from '@chronolog/ui/app'

type Shape = 'nat' | 'int' | 'text' | 'bool' | 'bytes' | { readonly kind: string } | { readonly list: Shape } | { readonly maybe: Shape } | { readonly pair: readonly [Shape, Shape] }
type Kind = { readonly fields: readonly (readonly [string, Shape])[] } | { readonly cases: readonly (readonly [string, readonly Shape[]])[]; readonly plain: boolean }
interface Forms { readonly kinds: Readonly<Record<string, Kind>>; readonly named: Readonly<Record<'state' | 'command', Shape>> }

/** `Pay.State` is `PayState`. Of several apps put together, such as `Ui.Each[…]`, only the parts have a name. */
const called = (kind: string): string => kind.replaceAll('.', '')
const isNamed = (kind: string): boolean => /^[\w.]+$/.test(kind)
const shown = (shape: Shape): string => {
  if (typeof shape === 'string') return { nat: 'Nat', int: 'Nat', text: 'string', bool: 'boolean', bytes: 'Hex' }[shape]
  if ('kind' in shape) return called(shape.kind)
  if ('list' in shape) return `readonly ${typeof shape.list === 'object' && 'maybe' in shape.list ? `(${shown(shape.list)})` : shown(shape.list)}[]`
  if ('maybe' in shape) return `${shown(shape.maybe)} | null`
  return `readonly [${shape.pair.map(shown).join(', ')}]`
}
const inside = (shape: Shape): readonly string[] => typeof shape === 'string' ? [] : 'kind' in shape ? [shape.kind] : 'list' in shape ? inside(shape.list) : 'maybe' in shape ? inside(shape.maybe) : shape.pair.flatMap(inside)

/** `programs`: what Lean made of each app, by the name of its module. Two apps that mean different things by one name can't both be right. */
export function wireTypes(programs: Readonly<Record<string, string>>): string {
  const all = new Map<string, string>()
  for (const [module, program] of Object.entries(programs)) {
    const { kinds, named } = makeApp(program, module, { quick: true }).forms as unknown as Forms, seen = new Set<string>()
    const take = (kind: string): void => {
      if (seen.has(kind)) return
      seen.add(kind)
      const is = kinds[kind]
      if (!is) throw new Error(`${module}: nothing says what ${kind} is`)
      const parts = 'fields' in is ? is.fields.map(([, shape]) => shape) : is.cases.flatMap(([, shapes]) => shapes)
      if (isNamed(kind)) {
        const text = 'fields' in is
          ? `{\n${is.fields.map(([name, shape]) => `  readonly ${name}: ${shown(shape)}\n`).join('')}}`
          : is.cases.map(([name, shapes]) => is.plain ? `'${name}'` : `readonly [${[`'${name}'`, ...shapes.map(shown)].join(', ')}]`).join(' | ')
        const before = all.get(kind)
        if (before !== undefined && before !== text) throw new Error(`${kind} is one thing in ${module} and another elsewhere`)
        all.set(kind, text)
      }
      for (const shape of parts) inside(shape).forEach(take)
    }
    for (const shape of [named.state, named.command]) inside(shape).forEach(take)
  }
  return `/** Made by \`pnpm ui all\` from what Lean says of the apps in \`formal/pay\` (\`scripts/wire.ts\`). Don't change it here: a test compares the two. */

/** A whole number. As a text where it is too large for one of JavaScript's. */
export type Nat = number | string
/** Bytes, in hex. */
export type Hex = string
${[...all].sort(([a], [b]) => (a < b ? -1 : 1)).map(([kind, text]) => `export type ${called(kind)} = ${text}\n`).join('')}`
}
