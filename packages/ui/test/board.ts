/** A whole app in a browser, on a log with two devices: `node_modules/.bin/tsx packages/ui/test/board.ts chromium [aria | material] [folder for pictures]`, after `ui take`, `ui spec` and `ui release Board`. The log checks the proof first, and what runs is made of what it took. */
import assert from 'node:assert/strict'
import { mkdir, readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { chromium, firefox, webkit } from 'playwright-core'
import { buildTry } from '../src/build.js'

const [engine = 'chromium', components = 'aria', shots] = process.argv.slice(2), made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
const files = await buildTry({ program: new TextDecoder().decode(await made('Board.program')), module: 'Board', title: 'Tasks', components: components as 'aria', release: { spec: await made('Board.spec.json'), release: await made('Board.release') } })
const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch(), page = await browser.newPage({ viewport: { width: 1600, height: 900 } }), errors: string[] = []
if (shots) await mkdir(shots, { recursive: true })
try {
  page.on('pageerror', e => errors.push(e.message)); page.on('console', m => { if (m.type() === 'error') errors.push(m.text()) })
  await page.route('http://localhost:8123/**', async route => {
    const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = files[name as keyof typeof files]
    await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
  })
  page.setDefaultTimeout(8_000)
  const step = async (what: string, run: () => Promise<unknown>) => { const t = Date.now(); await run(); console.log(`${engine}, ${components}: ${what}, ${Date.now() - t} ms`) }
  const a = page.locator('#a'), b = page.locator('#b'), lane = (who: typeof a, key: string) => who.locator(`[data-lane=${key}]`), shot = (name: string) => (shots ? page.screenshot({ path: join(shots, `${engine}-${components}-board-${name}.png`) }) : null)
  const drag = async (from: typeof a, to: typeof a) => {
    const [x, y] = [(await from.boundingBox())!, (await to.boundingBox())!]
    await page.mouse.move(x.x + x.width / 2, x.y + x.height / 2); await page.mouse.down(); await page.mouse.move(y.x + y.width / 2, y.y + 200, { steps: 8 }); await page.waitForTimeout(80); await page.mouse.move(y.x + y.width / 2, y.y + 202); await page.waitForTimeout(80); await page.mouse.up()
    // Playwright's WebKit ends a drag without `pointercancel` and `dragend`, and leaves out the next `pointerdown`
    if (engine === 'webkit') await page.mouse.click(5, 5)
  }
  await step('open', async () => { await page.goto('http://localhost:8123/'); await a.getByRole('heading', { name: 'Tasks' }).waitFor(); await b.getByRole('heading', { name: 'Tasks' }).waitFor() })
  for (const title of ['Write the plan', 'Read the proofs', 'Try it on a phone']) await step(`Ada adds “${title}”`, async () => {
    await a.getByRole('button', { name: 'New card' }).click()
    await page.getByRole('dialog').getByLabel('Title').pressSequentially(title); await page.keyboard.press('Enter')
    await lane(a, 'todo').getByText(title).waitFor(); await lane(b, 'todo').getByText(title).waitFor()
  })
  await step('Bea drags one to Doing', async () => { await drag(lane(b, 'todo').getByText('Write the plan'), lane(b, 'doing')); await lane(b, 'doing').getByText('Write the plan').waitFor(); await lane(a, 'doing').getByText('Write the plan').waitFor() })
  await shot('board')
  await step('Bea cannot remove what Ada wrote', async () => {
    await lane(b, 'doing').getByText('Write the plan').click()
    assert(await page.getByRole('button', { name: 'Remove' }).isDisabled())
    await page.getByLabel('Notes').pressSequentially('With all that is asked for'); await shot('card'); await page.getByRole('button', { name: 'Save' }).click()
    await lane(a, 'doing').getByText('With all that is asked for').waitFor()
  })
  await step('Ada searches', async () => { await a.getByLabel('Search').pressSequentially('proof'); await a.getByText('Try it on a phone').waitFor({ state: 'detached' }); assert.equal(await a.locator('.ui-card-item').count(), 1); await a.getByLabel('Search').fill('') })
  await step('the table and the numbers', async () => {
    await a.getByRole('tab', { name: 'Table' }).click(); await a.getByRole('columnheader', { name: 'Title' }).click()
    await a.getByRole('row').nth(1).getByText('Write the plan').waitFor(); await b.getByRole('tab', { name: 'Numbers' }).click(); await b.getByRole('button', { name: /To do.*2/su }).waitFor(); await shot('table')
  })
  await step('Ada removes hers', async () => { await a.getByRole('row', { name: /Try it/u }).click(); await page.getByRole('button', { name: 'Remove' }).click(); await b.getByRole('button', { name: /To do.*1/su }).waitFor(); await a.getByText('Try it on a phone').waitFor({ state: 'detached' }) })
  assert.deepEqual(errors, [])
  console.log(`${engine}, ${components}: passed`)
} catch (error) { process.exitCode = 1; console.log(`${engine}, ${components}: FAILED`, (error as Error).message.slice(0, 900), errors.slice(0, 5)); if (shots) await page.screenshot({ path: join(shots, `${engine}-failed.png`) }).catch(() => {}) } finally { await browser.close() }
