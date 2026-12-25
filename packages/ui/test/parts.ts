/**
 * Every component of the catalogue in a browser, held to what Lean says of it: `node_modules/.bin/tsx packages/ui/test/parts.ts chromium [aria | material] [folder for pictures]`, after `ui lists`. Each library is held
 * to the same.
 *
 * - All words of `shows` can be seen.
 * - A gesture says the event that is expected here, `acts` allows it, and its words stand on what was acted on.
 * - What isn't enabled says nothing.
 */
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { chromium, firefox, webkit, type Locator, type Page } from 'playwright-core'
import { catalogueModule } from '../src/app.js'
import type { Catalogue } from '../src/catalogue.js'
import type { Lean } from '../src/translate.js'

const [engine = 'chromium', library = 'aria', shots] = process.argv.slice(2)
type Kind = keyof Catalogue
/** `on`: what was acted on. `gone`: what was there only during the gesture, by the words that could be read on it. */
interface Try<K extends Kind> { readonly name: string; readonly says: readonly Catalogue[K]['event'][]; readonly did: (page: Page) => Promise<readonly (Locator | string)[] | void> }
interface Case<K extends Kind = Kind> { readonly is: K; readonly props: Catalogue[K]['props']; readonly tries: readonly Try<K>[] }
const cases: Case[] = []
const part = <K extends Kind>(is: K, props: Catalogue[K]['props'], ...tries: Try<K>[]) => { cases.push({ is, props, tries } as unknown as Case) }
const look = async (at: Locator): Promise<string> => { await at.waitFor(); return at.innerText() }
/** All that is drawn of it. */
const whole = (page: Page): Locator => page.locator('#app > *:visible').first()
const press = (name: string, role: Parameters<Page['getByRole']>[0] = 'button') => async (page: Page) => { const b = page.getByRole(role, { name, exact: true }); await b.click(); return [b] }

part('text', { tone: 'plain', text: 'A sentence' }); part('text', { tone: 'title', text: 'A title' }); part('text', { tone: 'code', text: '<b>not bold</b>' })
part('badge', { tone: 'good', label: 'Paid' }); part('note', { tone: 'bad', title: 'Not done', text: 'There is too little' }); part('person', { name: 'Ada Lovelace', detail: 'Owner' })
part('meter', { label: 'Used', value: 3, max: 12 }); part('link', { label: 'The handbook', host: 'docs.example.org', path: 'a/b' }); part('link', { label: 'Elsewhere', host: 'evil.example/x?', path: 'a' })
part('box', { layout: 'row' }); part('frame', { title: 'Tasks', detail: 'Of the team' })
part('dialog', { title: 'Card', look: 'window' },
  { name: 'its button', says: ['closed'], did: async p => { const d = p.getByRole('dialog', { name: 'Card' }), words = await look(d); await p.getByRole('button', { name: 'Close Card' }).click(); return [words] } },
  { name: 'Escape', says: ['closed'], did: async p => { const words = await look(p.getByRole('dialog', { name: 'Card' })); await p.keyboard.press('Escape'); return [words] } })
part('dialog', { title: 'Beside', look: 'side' }, { name: 'a press outside', says: ['closed'], did: async p => { const words = await look(p.getByRole('dialog', { name: 'Beside' })); await p.mouse.click(20, 300); return [words] } })
part('fold', { title: 'More', isOpen: false }, { name: 'a press', says: ['toggled'], did: press('More') })
part('fold', { title: 'More', isOpen: true }, { name: 'a press', says: ['toggled'], did: press('More') })
const three = [{ key: 'a', label: 'First' }, { key: 'b', label: 'Second' }, { key: 'c', label: 'Third' }]
part('tabs', { label: 'View', tabs: three, current: 'a' }, { name: 'a press', says: [['chose', 'b']], did: press('Second', 'tab') }, { name: 'a press on the one that is open', says: [], did: async p => { await press('First', 'tab')(p) } },
  { name: 'an arrow key', says: [['chose', 'b']], did: async p => { await p.getByRole('tab', { name: 'First' }).focus(); await p.keyboard.press('ArrowRight'); return [p.getByRole('tab', { name: 'Second' })] } })
for (const looks of ['main', 'plain', 'quiet', 'danger'] as const) part('button', { label: 'Pay 12.50', look: looks, enabled: true }, { name: 'a press', says: ['pressed'], did: press('Pay 12.50') })
part('button', { label: 'Pay', look: 'main', enabled: true }, { name: 'Enter', says: ['pressed'], did: async p => { const b = p.getByRole('button', { name: 'Pay' }); await b.focus(); await p.keyboard.press('Enter'); return [b] } })
part('button', { label: 'Pay', look: 'main', enabled: false }, { name: 'a press while it is not enabled', says: [], did: async p => { await p.getByRole('button', { name: 'Pay' }).click({ force: true }) } })
part('menu', { label: 'Actions', items: three }, { name: 'a choice', says: [['chose', 'b']], did: async p => { const b = p.getByRole('button', { name: 'Actions' }), words = await look(b); await b.click(); const i = p.getByRole('menuitem', { name: 'Second' }), its = await look(i); await i.click(); return [words, its] } })
for (const kind of ['line', 'area', 'search', 'secret'] as const) part('field', { label: 'Title', kind, value: '', hint: null, error: null, enabled: true },
  { name: 'typing', says: [['typed', 'a'], ['typed', 'ab'], ...(kind === 'area' ? [] : [['entered'] as const])], did: async p => { await p.getByLabel('Title').pressSequentially('ab', { delay: 0 }); if (kind !== 'area') await p.keyboard.press('Enter'); return [whole(p)] } })
part('field', { label: 'Title', kind: 'area', value: 'What stands\nthere', hint: null, error: null, enabled: true })
part('field', { label: 'Title', kind: 'line', value: 'x', hint: null, error: 'It needs a title', enabled: false }, { name: 'typing while it is not enabled', says: [], did: async p => { await p.locator('input').click({ force: true }); await p.keyboard.type('a') } })
for (const looks of ['checkbox', 'switch'] as const) {
  part('toggle', { label: 'Tell me', look: looks, isOn: false, enabled: true }, { name: 'a press', says: [['set', true]], did: async p => { const t = p.locator('#app label'); await t.click(); return [t] } })
  part('toggle', { label: 'Tell me', look: looks, isOn: true, enabled: false }, { name: 'a press while it is not enabled', says: [], did: async p => { await p.locator('#app label').click({ force: true }) } })
}
part('choice', { label: 'Lane', look: 'menu', options: three, chosen: 'a', enabled: true }, { name: 'a choice', says: [['chose', 'c']], did: async p => { const words = await look(whole(p)); await p.locator('#app').getByRole('button').or(p.locator('#app').getByRole('combobox')).first().click(); const o = p.getByRole('option', { name: 'Third' }), its = await look(o); await o.click(); return [words, its] } })
part('choice', { label: 'Lane', look: 'search', options: three, chosen: null, enabled: true }, { name: 'typing and a choice', says: [['chose', 'b']], did: async p => { const words = await look(whole(p)); await p.getByRole('combobox').pressSequentially('sec'); const o = p.getByRole('option', { name: 'Second' }), its = await look(o); await o.click(); return [words, its] } })
part('choice', { label: 'Lane', look: 'radio', options: three, chosen: 'a', enabled: true }, { name: 'a press', says: [['chose', 'b']], did: async p => { await p.locator('#app label', { hasText: 'Second' }).click(); return [whole(p)] } })
part('choice', { label: 'Lane', look: 'segments', options: three, chosen: 'a', enabled: true }, { name: 'a press', says: [['chose', 'b']], did: async p => { await p.locator('#app button', { hasText: 'Second' }).click(); return [whole(p)] } })
part('choices', { label: 'Who', options: three, chosen: ['a'] }, { name: 'one more', says: [['set', 'b', true]], did: async p => { await p.locator('#app label', { hasText: 'Second' }).click(); return [whole(p)] } }, { name: 'one less', says: [['set', 'a', false]], did: async p => { await p.locator('#app label', { hasText: 'First' }).click(); return [whole(p)] } })
part('number', { label: 'How many', look: 'field', value: 3, min: 0, max: 5, step: 1 }, { name: 'one more', says: [['set', 4]], did: async p => { await p.getByRole('button', { name: /Increase/u }).click(); return [whole(p)] } },
  { name: 'more than there may be', says: [['set', 5]], did: async p => { await p.locator('input').first().fill('99'); await p.keyboard.press('Enter'); return [whole(p)] } })
part('number', { label: 'Volume', look: 'slider', value: 3, min: 0, max: 10, step: 1 }, { name: 'an arrow key', says: [['set', 4]], did: async p => { await p.getByRole('slider').focus(); await p.keyboard.press('ArrowRight'); return [whole(p)] } })
part('date', { label: 'Due', value: '2026-12-25' }, { name: 'another day', says: [['set', '2026-12-26']], did: async p => { const words = await look(whole(p)); if (library === 'material') await p.getByLabel('Due').fill('2026-12-26'); else { await p.getByRole('button', { name: /calendar for Due/u }).click(); await p.getByRole('button', { name: /December 26/u }).click() } return [words] } })
part('rating', { label: 'How was it', value: 2, max: 5, enabled: true }, { name: 'four', says: [['set', 4]], did: async p => { await p.getByRole('radio', { name: '4 of 5' }).focus(); await p.keyboard.press('Space'); return [whole(p)] } })
part('rating', { label: 'How was it', value: 2, max: 5, enabled: false }, { name: 'a press while it is not enabled', says: [], did: async p => { await p.getByRole('radio', { name: '4 of 5' }).click({ force: true }) } })
part('editor', { label: 'Program', language: 'javascript', value: 'let a = 1' }, { name: 'typing', says: [['typed', 'let a = 12']], did: async p => { await p.locator('.cm-content').click(); await p.keyboard.press('End'); await p.keyboard.type('2'); return [p.locator('.ui-editor')] } })
part('items', { label: 'People', items: [{ key: 'a', title: 'Ada', detail: 'Owner' }, { key: 'b', title: 'Bea', detail: null }] }, { name: 'a press', says: [['opened', 'b']], did: press('Bea', 'row') })
/** With the keys, as somebody does who can't use a mouse: Enter on the handle, the way to where it goes, and Enter. */
const byKeys = async (p: Page, what: string, to: (p: Page) => Promise<void>) => { const h = p.getByRole('button', { name: `Move ${what}` }); await h.focus(); await p.keyboard.press('Enter'); await to(p); await p.keyboard.press('Enter') }
const drag = async (p: Page, from: Locator, to: Locator, way: 'top' | 'middle' | 'bottom' = 'middle') => {
  const [a, b] = [(await from.boundingBox())!, (await to.boundingBox())!], y = b.y + (way === 'top' ? 3 : way === 'bottom' ? b.height - 3 : b.height / 2)
  await p.mouse.move(a.x + a.width / 2, a.y + a.height / 2); await p.mouse.down()
  await p.mouse.move(b.x + b.width / 2, y - 2, { steps: 8 })
  // Nobody lets go in the instant they arrive, and where it would go is known only once the browser has said that it is over that
  await p.waitForTimeout(80); await p.mouse.move(b.x + b.width / 2, y); await p.waitForTimeout(80); await p.mouse.up()
}
part('order', { label: 'Steps', items: three }, { name: 'the last one before the first', says: [['moved', 'c', 'a']], did: async p => { const c = p.getByRole('row', { name: 'Third' }), a = p.getByRole('row', { name: 'First' }), words = [await look(c), await look(a)]; await drag(p, c, a, 'top'); return words } },
  { name: 'the first one to the end', says: [['moved', 'a', null]], did: async p => { const c = p.getByRole('row', { name: 'Third' }), a = p.getByRole('row', { name: 'First' }), words = [await look(a)]; await drag(p, a, c, 'bottom'); return words } })
const table: Catalogue['table']['props'] = { label: 'Accounts', columns: [{ key: 'name', label: 'Name', isNumber: false }, { key: 'has', label: 'Has', isNumber: true }], rows: [{ key: 'a', cells: ['Ada', '5000'] }, { key: 'b', cells: ['Bea', '700'] }], sorted: { column: 'name', down: false } }
part('table', table, { name: 'a press on a row', says: [['opened', 'b']], did: async p => { const r = p.getByRole('row', { name: /Bea/u }); await r.click(); return [r] } }, { name: 'a press on a column', says: [['sorted', 'has']], did: press('Has', 'columnheader') }, { name: 'a press on the column it is sorted by', says: [['sorted', 'name']], did: async p => { const c = p.getByRole('columnheader', { name: 'Name' }); await c.click(); return [c] } })
part('tree', { label: 'Files', nodes: [{ key: 'd', parent: null, label: 'docs' }, { key: 'r', parent: 'd', label: 'read me' }, { key: 's', parent: null, label: 'src' }, { key: 'm', parent: 's', label: 'main' }], opened: ['d'], current: 'r' },
  { name: 'a press', says: [['chose', 's']], did: async p => { const r = p.getByRole('row', { name: 'src' }); await r.click(); return [r] } }, { name: 'opening', says: [['set', 's', true]], did: async p => { const r = p.getByRole('row', { name: 'src' }); await r.locator('button').click(); return [r] } },
  { name: 'closing', says: [['set', 'd', false]], did: async p => { const r = p.getByRole('row', { name: 'docs' }); await r.locator('button').click(); return [r] } })
const board: Catalogue['board']['props'] = { label: 'Tasks', lanes: [{ key: 'todo', label: 'To do' }, { key: 'done', label: 'Done' }, { key: 'later', label: 'Later' }], cards: [{ key: 'a', title: 'Write the plan', detail: 'soon', lane: 'todo' }, { key: 'b', title: 'Read it', detail: null, lane: 'done' }, { key: 'c', title: 'Ship', detail: null, lane: 'todo' }] }
const card = (p: Page, name: string) => p.getByRole('row', { name }), lane = (p: Page, key: string) => p.locator(`[data-lane=${key}]`)
part('board', board, { name: 'a press on a card', says: [['opened', 'a']], did: press('Write the plan', 'row') },
  { name: 'a card into another lane', says: [['dropped', 'a', 'done']], did: async p => { const words = await look(card(p, 'Write the plan')); await drag(p, card(p, 'Write the plan'), lane(p, 'done').getByRole('grid')); return [words, lane(p, 'done')] } },
  { name: 'a card into an empty lane', says: [['dropped', 'c', 'later']], did: async p => { const words = await look(card(p, 'Ship')); await drag(p, card(p, 'Ship'), lane(p, 'later').getByRole('grid')); return [words, lane(p, 'later')] } },
  { name: 'a card where it is', says: [], did: async p => { await drag(p, card(p, 'Write the plan'), lane(p, 'todo').getByRole('grid')) } },
  { name: 'a card with the keys', says: [['dropped', 'a', 'done']], did: async p => { const words = await look(card(p, 'Write the plan')); await byKeys(p, 'Write the plan', async q => { for (let i = 0; i < 8 && !(await q.evaluate(() => document.activeElement?.closest('[data-lane=done]') != null)); i++) await q.keyboard.press('Tab') }); return [words, lane(p, 'done')] } })
for (const looks of ['bars', 'line', 'share'] as const) part('chart', { label: 'Cards in each lane', look: looks, points: [{ key: 'a', label: 'To do', value: 12 }, { key: 'b', label: 'Doing', value: 0 }, { key: 'c', label: 'Done', value: 31 }] },
  { name: 'a press', says: [['chose', 'c']], did: async p => { const b = p.getByRole('button', { name: /Done/u }); await b.click(); return [b] } })

const here = fileURLToPath(new URL('.', import.meta.url)), dir = await mkdtemp(join(tmpdir(), 'ui-parts-'))
let failed = 0
try {
  const made = await build({ entryPoints: [join(here, 'parts-page.tsx')], bundle: true, format: 'iife', write: false, minify: true, define: { 'process.env.NODE_ENV': '"production"' }, jsx: 'automatic' })
  const css = await readFile(join(here, '../src/web/style.css'), 'utf8'), html = `<!doctype html><html lang="en"><meta charset="utf-8"><title>Parts</title><style>body{margin:24px}${css}</style><body></body></html>`
  await writeFile(join(dir, 'catalogue.mjs'), catalogueModule(await readFile(join(here, '../../../formal/ui/out/Ui.program'), 'utf8')))
  const lean = await import(join(dir, 'catalogue.mjs')) as Lean, words = (x: unknown) => lean.items(x).map(w => lean.now(w) as string)
  const about = (is: Kind) => { const [, , , , shows, acts] = lean.read('Ui.Component', lean.roots[`Ui.${is}`]); return { shows, acts } }
  const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch(), untried = new Set(Object.keys(lean.roots).map(r => r.slice(3)))
  if (shots) await mkdir(shots, { recursive: true })
  const one = async (page: Page, { is, props, tries }: Case, nth: number): Promise<void> => {
    const errors: string[] = [], say = (what: string, is: string | null) => { if (is !== null) { failed++; console.log(`✗ ${engine}, ${library}: ${what}: ${is}`) } }
    page.removeAllListeners('pageerror'); page.on('pageerror', e => errors.push(e.message))
    const p = lean.into(`Ui.${is}.props`, props), { shows, acts } = about(is), node = { 0: { is, props, inside: ['1'] }, 1: { is: 'text', props: { tone: 'plain', text: 'Within' }, inside: [] } }
    untried.delete(is)
    const draw = () => page.evaluate(({ n, library }) => { (window as unknown as { draw(n: unknown, library: string): void }).draw(n, library) }, { n: node, library })
    await draw()
    const held = await page.locator('input:visible, textarea:visible').evaluateAll(all => all.map(i => (i as HTMLInputElement).value))
    for (const w of words(lean.call(shows, p))) if (w !== '' && !held.includes(w)) say(`${is} shows ${JSON.stringify(w)}`, await page.getByText(w, { exact: true }).or(page.getByText(w)).locator('visible=true').first().waitFor({ timeout: 2000 }).then(() => null, () => 'nobody can see it'))
    if (shots) await page.screenshot({ path: join(shots, `${engine}-${String(nth).padStart(2, '0')}-${is}.png`) })
    for (const t of tries) {
      await draw()
      const name = `${is}, ${t.name}`
      try {
        const on = await t.did(page), said = async () => (await page.evaluate(() => (window as unknown as { said: { event: unknown }[] }).said)).map(s => s.event)
        for (let i = 0; i < 40 && (await said()).length < t.says.length; i++) await page.waitForTimeout(25)
        await page.waitForTimeout(t.says.length === 0 ? 150 : 30)
        const events = await said()
        say(name, JSON.stringify(events) === JSON.stringify(t.says) ? null : `said ${JSON.stringify(events)}, not ${JSON.stringify(t.says)}`)
        const there = (await Promise.all((on ?? []).map(l => (typeof l === 'string' ? l : l.first().innerText())))).join('\n')
        for (const e of events) {
          const [allowed, on_] = lean.read('Option', lean.call(acts, p, lean.into(`Ui.${is}.event`, e)))
          say(name, allowed === 'some' ? null : `Lean doesn't allow ${JSON.stringify(e)}`)
          if (allowed === 'some') for (const w of words(on_)) say(name, there.includes(w) ? null : `${JSON.stringify(w)} doesn't stand on what was acted on, but ${JSON.stringify(there)}`)
        }
      } catch (error) { say(name, (error as Error).message.split('\n')[0]!) }
    }
    say(is, errors.length > 0 ? errors.join('; ') : null)
  }
  const queue = cases.map((c, i) => [c, i] as const)
  await Promise.all(Array.from({ length: 4 }, async () => {
    const context = await browser.newContext({ viewport: { width: 900, height: 640 }, locale: 'en-US' }), page = await context.newPage()
    page.setDefaultTimeout(4000)
    await page.route('http://localhost:8123/**', route => route.fulfill({ body: html, contentType: 'text/html' }))
    await page.goto('http://localhost:8123/'); await page.addScriptTag({ content: made.outputFiles[0]!.text })
    for (let next = queue.shift(); next; next = queue.shift()) await one(page, ...next)
  }))
  if (untried.size > 0) { failed++; console.log(`✗ no case for ${[...untried].join(', ')}`) }
  await browser.close()
  console.log(`${engine}, ${library}: ${cases.length} components, ${cases.reduce((n, c) => n + c.tries.length, 0)} gestures, ${failed === 0 ? 'all as Lean says' : `${failed} wrong`}; page ${Math.round(made.outputFiles[0]!.contents.length / 1024)} KB`)
} finally { await rm(dir, { recursive: true }) }
process.exitCode = failed === 0 ? 0 : 1
