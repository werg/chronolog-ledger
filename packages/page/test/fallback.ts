/** Paying, and leaving a pool, on the display without any library that takes over if one fails (`?fallback=1`), with the same Guard: `node_modules/.bin/tsx packages/page/test/fallback.ts [chromium|firefox|webkit]`, after `pnpm ui all`. */
import assert from 'node:assert/strict'
import { chromium, firefox, webkit } from 'playwright-core'
import { made, overLedger, tried } from '../scripts/apps.js'

const engine = process.argv[2] ?? 'chromium', errors: string[] = []
const [payFiles, poolFiles] = await Promise.all(['Pay', 'Pool'].map(async module => await tried({ program: new TextDecoder().decode(await made(`${module}.program`)), module, title: module, release: { spec: await made(`${module}.spec.json`), release: await made(`${module}.release`) }, over: await overLedger(module) }))) as [Readonly<Record<string, string>>, Readonly<Record<string, string>>]
const browser = await { chromium, firefox, webkit }[engine as 'chromium'].launch()
try {
  {
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    page.on('pageerror', e => errors.push(`fb-pay:${e.message}`))
    page.on('console', m => { if (m.type() === 'error') errors.push(`fb-pay:${m.text()}`) })
    await page.route('http://localhost:8126/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = payFiles[name]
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

  // Whoever has money in a pool gets out, also without any library
  {
    const page = await browser.newPage({ viewport: { width: 1600, height: 700 } })
    await page.route('http://localhost:8127/**', async route => {
      const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = poolFiles[name]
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

  assert.deepEqual(errors, [])
  console.log(`${engine} fallback: passed`)
} catch (error) {
  process.exitCode = 1
  console.log(`${engine} fallback: FAILED`, (error as Error).message.slice(0, 900), errors.slice(0, 5))
} finally { await browser.close() }
