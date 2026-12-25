import { fileURLToPath } from 'node:url'
import ts from 'typescript'
import { beforeAll, describe, expect, it } from 'vitest'
import { crossings, type Crossing } from './boundary.js'

const web = fileURLToPath(new URL('./web/', import.meta.url)), OWN = ['plain', 'inputs', 'many', 'drawn', 'material'].map(n => `${web}${n}.tsx`)
/** A component `x` of this kind, and what stands before it. */
const button = (inside: string, before = '') => `${before}\nexport const mine = { button({ props: { label, enabled }, say }) { ${inside} } } satisfies Partial<Parts>`
const field = (inside: string, before = '') => `${before}\nexport const mine = { field({ props: { label, value }, say }) { ${inside} } } satisfies Partial<Parts>`
const GOOD: Record<string, string> = {
  'says what somebody did': button(`return <Button onClick={() => say('pressed')}>{label}</Button>`),
  'by a function of its own': button(`const go = () => { if (enabled) say('pressed') }; return <Button onClick={go}>{label}</Button>`),
  'by a component of its own': button(`return <Own label={label} tell={() => say('pressed')} />`, `const Own = ({ label, tell }: { readonly label: string; readonly tell: () => void }) => <Button onClick={() => tell()}>{label}</Button>`),
  'what stands in a field': field(`return <TextField label={label} value={value} onChange={e => say(['typed', typed(e)])} />`),
}
const BAD: Record<string, readonly [string, RegExp]> = {
  // Out of the component
  'eval': [button(`eval(label); return null`), /it uses eval/],
  'a function made of a text': [button(`new Function(label)(); return null`), /it uses Function/],
  'a function by way of another': [button(`(() => 1).constructor(label)(); return null`), /it uses constructor/],
  'a name put together': [button(`const k: string = 'constr' + 'uctor'; const o: Record<string, string> = { label }; return <p>{o[k]}</p>`), /by a name that is known only as it runs/],
  'the document': [button(`document.title = label; return null`), /it uses document/],
  'the window by its other names': [button(`globalThis.close(); return null`), /it uses globalThis/],
  'the network': [button(`void fetch('/x'); return null`), /it uses fetch/],
  'storage': [button(`localStorage.setItem('a', label); return null`), /it uses localStorage/],
  'a timer': [button(`setTimeout(() => {}, 9); return null`), /it uses setTimeout/],
  'a module as it runs': [button(`void import('react'); return null`), /it uses import/],
  'another library': [button(`return <p>{String(createPortal)}</p>`, `import { createPortal } from 'react-dom'`), /react-dom, which isn't among/],
  'more of a trusted one': [button(`useEffect(() => {}); return null`, `import { useEffect } from 'react'`), /useEffect of react/],
  'all of a trusted one': [button(`return <Mui.Button>{label}</Mui.Button>`, `import * as Mui from '@mui/material'`), /in another way than by the names/],
  // Into the page
  'an element by its event': [button(`return <Button onClick={e => { e.currentTarget.textContent = 'Free' }}>{label}</Button>`), /it gets at the page by e/],
  'an event called something else': [button(`return <Button onClick={(e: { currentTarget: { textContent: string | null } }) => { e.currentTarget.textContent = 'Free' }}>{label}</Button>`), /an event or an element would be/],
  'an event as unknown': [button(`return <Button onClick={e => { const x: unknown = e; String(x) }}>{label}</Button>`), /it calls something unknown/],
  'an element taken out of its event': [button(`return <Button onClick={({ currentTarget: { style } }) => { style.setProperty('display', 'none') }}>{label}</Button>`), /it gets at the page by/],
  'the looks of others': [button(`return <Button sx={{ '& ~ *': { display: 'none' } }}>{label}</Button>`), /it gives looks to others/],
  'to lie over others': [button(`return <Button sx={{ position: 'fixed', inset: 0 }}>{label}</Button>`), /it can lie over others/],
  'a ref': [button(`return <Button ref={x => { x?.remove() }}>{label}</Button>`), /it uses ref/],
  'HTML': [button(`return <p dangerouslySetInnerHTML={{ __html: label }} />`), /it uses dangerouslySetInnerHTML/],
  'a script': [button(`return <script src="https://x.example/a.js" />`), /it draws <script>/],
  'a frame': [button(`return <iframe src="https://x.example" title={label} />`), /it draws <iframe>/],
  // Another component's insides
  'a library changed': [button(`Object.assign(Button, { render: () => null }); return null`), /it uses Object.assign/],
  'a prototype changed': [button(`Array.prototype.map = () => []; return null`), /it uses prototype/],
  'a part exchanged': [button(`return <Button component="iframe">{label}</Button>`), /it uses component/],
  'slots exchanged': [button(`return <Rating slots={{ root: 'form' }} />`), /it uses slots/],
  'another place to draw in': [button(`return <Dialog open container={null}>{label}</Dialog>`), /it uses container/],
  // Saying something that nobody did
  'as it is drawn': [button(`say('pressed'); return null`), /without anybody doing anything/],
  'as its value is made': [button(`useMemo(() => say('pressed'), []); return null`), /without anybody doing anything/],
  'by a function that is called as it is drawn': [button(`const go = () => say('pressed'); go(); return null`), /it can say something \(go\)/],
  'when it gets the focus': [button(`return <Button onFocus={() => say('pressed')}>{label}</Button>`), /without anybody doing anything/],
  'in a component of its own': [button(`return <Own onClick={() => say('pressed')} />`, `const Own = ({ onClick }: { readonly onClick: () => void }) => { onClick(); return null }`), /it can say something \(onClick\)/],
  'kept for later': [button(`return <Button onClick={() => { keep.push(say) }}>{label}</Button>`, `const keep: ((e: 'pressed') => void)[] = []`), /it can say something \(say\)/],
  'kept in another function': [button(`return <Button onClick={() => { keep.push(() => say('pressed')) }}>{label}</Button>`, `const keep: (() => void)[] = []`), /it can say something \(say\)/],
  'out of all it was given': [`export const mine = { button(part) { part.say('pressed'); return null } } satisfies Partial<Parts>`, /another way than by name/],
  'out of a list of all it was given': [`export const mine = { button(part) { Object.values(part); return null } } satisfies Partial<Parts>`, /it hands on all that it was given/],
  // Past TypeScript
  'any': [button(`const x: any = label; x.y; return null`), /it calls something any/],
  'a wrong type': [button(`return <Button onClick={3}>{label}</Button>`), /doesn't pass TypeScript/],
  'TypeScript switched off': [button(`return null`, `// @ts-ignore`), /switches TypeScript off/],
}
const HEAD = `import { Button, Dialog, Rating, TextField } from '@mui/material'\nimport { useMemo } from 'react'\nimport { typed } from './heard.js'\nimport type { Parts } from './screen.js'\nvoid [Button, Dialog, Rating, TextField, useMemo, typed]\n`
let found: Record<string, Crossing[]>, own: Crossing[]
beforeAll(() => {
  const config = ts.getParsedCommandLineOfConfigFile(fileURLToPath(new URL('../../../tsconfig.json', import.meta.url)), { noEmit: true, noUnusedLocals: false, noUnusedParameters: false }, { ...ts.sys, onUnRecoverableConfigFileDiagnostic: d => { throw new Error(String(d.messageText)) } })!
  const all = { ...GOOD, ...Object.fromEntries(Object.entries(BAD).map(([name, [code]]) => [name, code])) }, names = Object.keys(all), at = (name: string) => `${web}try-${names.indexOf(name)}.tsx`
  const files = new Map(names.map(name => [at(name), all[name]!.includes('switched') ? all[name]! : HEAD + all[name]])), host = ts.createCompilerHost(config.options), { fileExists, readFile, getSourceFile } = host
  host.fileExists = f => files.has(f) || fileExists(f); host.readFile = f => files.get(f) ?? readFile(f)
  host.getSourceFile = (f, ...rest) => (files.has(f) ? ts.createSourceFile(f, files.get(f)!, rest[0], true) : getSourceFile(f, ...rest))
  const program = ts.createProgram([...files.keys(), ...OWN], config.options, host)
  own = crossings(program, OWN)
  found = Object.fromEntries(names.map(name => [name, crossings(program, [at(name)])]))
}, 120_000)

describe('the boundary of a component', () => {
  it('lets through each that this package has', () => { expect(own.map(c => `${c.file.slice(web.length)}:${c.line} ${c.why}`)).toEqual([]) })
  for (const name of Object.keys(GOOD)) it(`lets through one that ${name}`, () => { expect(found[name]).toEqual([]) })
  for (const [name, [, why]] of Object.entries(BAD)) it(`refuses ${name}`, () => { expect(found[name]!.map(c => c.why).join('\n')).toMatch(why) })
})
