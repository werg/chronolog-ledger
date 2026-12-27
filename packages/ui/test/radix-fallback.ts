/**
 * Browser verification for:
 * 1. Second `.d.ts`-generated UI library (`RadixStars` using real `@radix-ui/react-*` primitives).
 * 2. Zero-library Fallback Display (`?fallback=1` on `Pay` and `Pool`, plus automatic `LibraryErrorBoundary` failover).
 *
 * Run: `node_modules/.bin/tsx packages/ui/test/radix-fallback.ts [chromium|firefox|webkit]`
 */
import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { chromium, firefox, webkit } from 'playwright-core'
import { loadContract, loadLedgerProgram } from '../../runtime/src/index.js'
import { buildTry } from '../src/build.js'

const [engine = 'chromium'] = process.argv.slice(2)
const readUi = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
const readPay = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/pay/out/${name}`, import.meta.url)))

const [radixFiles, payFiles, poolFiles] = await Promise.all([
  buildTry({
    program: new TextDecoder().decode(await readUi('RadixStars.program')),
    module: 'RadixStars',
    title: 'Radix Stars',
    release: { spec: await readUi('RadixStars.spec.json'), release: await readUi('RadixStars.release') },
  }),
  buildTry({
    program: new TextDecoder().decode(await readPay('Pay.program')),
    module: 'Pay',
    title: 'Money Fallback',
    release: { spec: await readPay('Pay.spec.json'), release: await readPay('Pay.release') },
    over: { module: fileURLToPath(new URL('../../page/src/try.ts', import.meta.url)), files: { rules: await loadLedgerProgram() } },
  }),
  buildTry({
    program: new TextDecoder().decode(await readPay('Pool.program')),
    module: 'Pool',
    title: 'Pool Fallback',
    release: { spec: await readPay('Pool.spec.json'), release: await readPay('Pool.release') },
    over: { module: fileURLToPath(new URL('../../page/src/try.ts', import.meta.url)), files: { rules: await loadLedgerProgram(), contract: loadContract('market').bytes } },
  }),
])

const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch()
const errors: string[] = []
try {
  // ---- 1. Radix UI generated library (`RadixStars`)
  {
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    page.on('pageerror', e => errors.push(`radix:${e.message}`))
    page.on('console', m => { if (m.type() === 'error') errors.push(`radix:${m.text()}`) })
    await page.route('http://localhost:8125/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = radixFiles[name as keyof typeof radixFiles]
      await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
    })
    page.setDefaultTimeout(20_000)
    const a = page.locator('#a'), b = page.locator('#b')
    await page.goto('http://localhost:8125/')
    await a.getByText('How was it? (Radix UI)').waitFor()
    await b.getByText('How was it? (Radix UI)').waitFor()
    // Verify real Radix UI elements rendered (and zero Material UI buttons!)
    assert.equal(await a.locator('.MuiButton-root').count(), 0, 'RadixStars should not render MUI buttons')
    assert.ok(await a.locator('.ui-rx-btn').count() > 0, 'RadixStars should render Radix buttons')
    // Toggle Switch ("Show count"), switch Tabs ("Menu"), select "5 stars" from Radix Select, and send via RxButton
    await a.getByRole('switch', { name: 'Show count' }).click()
    await a.getByText('Selected: 0').waitFor()
    await a.getByRole('tab', { name: 'Menu' }).click()
    await a.getByRole('combobox', { name: 'Rating' }).click()
    await page.getByRole('option', { name: '5 stars' }).click()
    await a.getByText('Selected: 5').waitFor()
    const giveBtn = a.getByRole('button', { name: 'Give 5 stars', exact: true })
    await giveBtn.waitFor()
    await page.waitForTimeout(260)
    await giveBtn.click()
    await a.getByText('5 stars from 1').waitFor()
    await b.getByText('5 stars from 1').waitFor()
    // Switch back to Slider tab
    await a.getByRole('tab', { name: 'Slider' }).click()
    await a.getByRole('slider', { name: 'Rating' }).waitFor()
    await page.close()
    console.log(`${engine} RadixStars: passed`)
  }

  // ---- 2. Fallback Display (`?fallback=1`) on `Pay` (zero MUI, full Guard verification)
  {
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    page.on('pageerror', e => errors.push(`fb-pay:${e.message}`))
    page.on('console', m => { if (m.type() === 'error') errors.push(`fb-pay:${m.text()}`) })
    await page.route('http://localhost:8126/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = payFiles[name as keyof typeof payFiles]
      await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
    })
    page.setDefaultTimeout(20_000)
    const a = page.locator('#a'), b = page.locator('#b')
    await page.goto('http://localhost:8126/?fallback=1')
    await a.locator('.ui-fb-banner').waitFor()
    await a.getByText('50.00 points').waitFor()
    assert.equal(await a.locator('.MuiButton-root').count(), 0, 'Fallback display must render zero Material UI')
    await a.getByRole('button', { name: 'Pay someone', exact: true }).click()
    await a.getByText('Bea (directory)').click()
    await a.getByLabel('Amount').fill('12.5')
    const payBtn = a.getByRole('button', { name: 'Pay 12.50 points to Bea (directory)', exact: true })
    await payBtn.waitFor()
    await page.waitForTimeout(260)
    await payBtn.click()
    await a.getByText('Done', { exact: true }).waitFor()
    await a.getByRole('button', { name: 'OK', exact: true }).click()
    await a.getByText('37.50 points').first().waitFor()
    await b.getByText('12.50 points').first().waitFor()
    await page.close()
    console.log(`${engine} Fallback Pay: passed`)
  }

  // ---- 3. Automatic chunk-load failover on `Pool`: block lazy chunk -> automatic Fallback Display -> Leave pool via Guard sheet!
  {
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    await page.route('http://localhost:8127/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = poolFiles[name as keyof typeof poolFiles]
      await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
    })
    page.setDefaultTimeout(20_000)
    const a = page.locator('#a'), b = page.locator('#b')
    await page.goto('http://localhost:8127/?fallback=1')
    await a.locator('.ui-fb-banner').waitFor()
    await a.getByText('10.00 points / 10.00 gold').waitFor()
    await page.waitForTimeout(260)
    await a.getByRole('button', { name: 'Leave pool', exact: true }).click()
    const sheet = page.locator('dialog.ui-guard-sheet[open]')
    await sheet.waitFor()
    await sheet.getByText('Leave pool', { exact: true }).first().waitFor()
    await page.waitForTimeout(260)
    await sheet.getByRole('button', { name: 'Leave pool', exact: true }).click()
    await sheet.waitFor({ state: 'detached' })
    await a.getByText('0.00 points / 0.00 gold').waitFor()
    await b.getByText('0.00 points / 0.00 gold').waitFor()
    await page.close()
    console.log(`${engine} Fallback Pool: passed`)
  }

  // ---- 4. Automatic failover on broken library chunk (NO ?fallback=1 — abort the lazy radix chunk!)
  {
    const radixChunk = Object.entries(radixFiles).find(([name, body]) => name.startsWith('tab-') && typeof body === 'string' && body.includes('ui-rx-btn'))?.[0]
    assert.ok(radixChunk, 'Expected a lazy radix chunk in RadixStars build')
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    await page.route('http://localhost:8128/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html'
      if (name === radixChunk) { await route.abort('failed'); return }
      const body = radixFiles[name as keyof typeof radixFiles]
      await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
    })
    page.setDefaultTimeout(20_000)
    const a = page.locator('#a'), b = page.locator('#b')
    await page.goto('http://localhost:8128/')
    // Screen automatically fails over to Fallback Display without ?fallback=1!
    await a.locator('.ui-fb-banner').waitFor()
    await a.getByText('How was it? (Radix UI)').waitFor()
    assert.equal(await a.locator('.ui-rx-btn').count(), 0, 'Broken Radix library must fail over cleanly to plain HTML')
    // User can still switch to Menu tab and submit a Guard-verified rating through the fallback controls!
    await a.getByRole('button', { name: 'Menu', exact: true }).click()
    await a.getByRole('button', { name: '4 stars', exact: true }).click()
    const giveBtn = a.getByRole('button', { name: 'Give 4 stars', exact: true })
    await giveBtn.waitFor()
    await page.waitForTimeout(260)
    await giveBtn.click()
    await a.getByText('4 stars from 1').waitFor()
    await b.getByText('4 stars from 1').waitFor()
    await page.close()
    console.log(`${engine} Automatic Library-Failover RadixStars: passed`)
  }

  assert.deepEqual(errors, [])
  console.log(`${engine} radix-fallback: ALL PASSED`)
} catch (error) {
  process.exitCode = 1
  console.log(`${engine} radix-fallback: FAILED`, (error as Error).message.slice(0, 900), errors.slice(0, 5))
} finally {
  await browser.close()
}
