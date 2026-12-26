/** The app that pays in a browser, on a ledger with two devices, taken from a log that checked its proof: `node_modules/.bin/tsx packages/ui/test/pay.ts chromium [folder for pictures]`, after `pnpm ui all`. */
import assert from 'node:assert/strict'
import { mkdir, readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { chromium, firefox, webkit } from 'playwright-core'
import { loadLedgerProgram } from '../../runtime/src/index.js'
import { buildTry } from '../src/build.js'

const [engine = 'chromium', shots] = process.argv.slice(2), made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/pay/out/${name}`, import.meta.url)))
const files = await buildTry({ program: new TextDecoder().decode(await made('Pay.program')), module: 'Pay', title: 'Money', release: { spec: await made('Pay.spec.json'), release: await made('Pay.release') },
  over: { module: fileURLToPath(new URL('../../page/src/try.ts', import.meta.url)), files: { rules: await loadLedgerProgram() } } })
const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch(), page = await browser.newPage({ viewport: { width: 1600, height: 700 } }), errors: string[] = []
if (shots) await mkdir(shots, { recursive: true })
try {
  page.on('pageerror', e => errors.push(e.message)); page.on('console', m => { if (m.type() === 'error') errors.push(m.text()) })
  await page.route('http://localhost:8124/**', async route => {
    const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = files[name as keyof typeof files]
    await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
  })
  page.setDefaultTimeout(20_000)
  const step = async (what: string, run: () => Promise<unknown>) => { const t = Date.now(); await run(); console.log(`${engine}: ${what}, ${Date.now() - t} ms`) }
  const a = page.locator('#a'), b = page.locator('#b'), press = (who: typeof a, name: string) => who.getByRole('button', { name, exact: true }).click(), shot = (name: string) => (shots ? page.screenshot({ path: join(shots, `${engine}-pay-${name}.png`) }) : null)
  await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('50.00 points').waitFor(); await b.getByText('Your balance').waitFor() })
  await shot('home')
  await step('Ada enters more than she has', async () => {
    await press(a, 'Pay someone'); await a.getByText('Bea').click(); await a.getByLabel('Amount').pressSequentially('50.01')
    assert(await a.getByRole('button', { name: 'Enter an amount that you have' }).isDisabled())
  })
  await step('Ada pays', async () => {
    await a.getByLabel('Amount').fill('12.5')
    const payBtn = a.getByRole('button', { name: 'Pay 12.50 points to Bea (directory)', exact: true })
    await payBtn.waitFor(); await page.waitForTimeout(260); await shot('amount')
    await payBtn.dblclick()
    await a.getByText('Done', { exact: true }).waitFor(); await shot('done')
  })
  await step('both have it, once', async () => { await press(a, 'OK'); await a.getByText('37.50 points').first().waitFor(); await b.getByText('12.50 points').first().waitFor() })
  assert.deepEqual(errors, [])
  console.log(`${engine}: passed`)
} catch (error) { process.exitCode = 1; console.log(`${engine}: FAILED`, (error as Error).message.slice(0, 900), errors.slice(0, 5)); if (shots) await page.screenshot({ path: join(shots, `${engine}-pay-failed.png`) }).catch(() => {}) } finally { await browser.close() }
