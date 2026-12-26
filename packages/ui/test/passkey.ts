/**
 * Paying out of what somebody's passkey owns, in a browser, with the approval window on an origin of its own: `node_modules/.bin/tsx packages/ui/test/passkey.ts chromium [folder for pictures]`, after `pnpm ui all`.
 * In Chromium a virtual authenticator has the passkey. The other two give a test none, so there only the passkey's own answer is made up.
 */
import assert from 'node:assert/strict'
import { mkdir, readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { chromium, firefox, webkit, type Page } from 'playwright-core'
import { loadLedgerProgram } from '../../runtime/src/index.js'
import { buildTry } from '../src/build.js'

const [engine = 'chromium', shots] = process.argv.slice(2), made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/pay/out/${name}`, import.meta.url)))
const PAGE = 'http://127.0.0.1:8126/', WINDOW = 'http://localhost:8127/', at = (path: string) => fileURLToPath(new URL(path, import.meta.url))
const [files, window] = await Promise.all([
  buildTry({ program: new TextDecoder().decode(await made('Pay.program')), module: 'Pay', title: 'Money', approval: WINDOW, over: { module: at('../../page/src/try.ts'), files: { rules: await loadLedgerProgram(), passkey: new Uint8Array([1]) } } }),
  build({ entryPoints: [at('./window.ts')], bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', external: ['module', 'node:*', 'binaryen'], loader: { '.wasm': 'binary' }, logLevel: 'silent' }).then(b => b.outputFiles[0]!.text),
])
const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch(), context = await browser.newContext({ viewport: { width: 1600, height: 700 } }), errors: string[] = []
const picture = async (of: Page, name: string): Promise<void> => { if (shots) await of.screenshot({ path: join(shots, `${engine}-passkey-${name}.png`) }) }
if (shots) await mkdir(shots, { recursive: true })
// The window would close itself, and a test's passkey with it. So it stays, and is asked again and again
await context.addInitScript({ content: `window.close = () => {}; { const open = window.open.bind(window); window.open = (url, _, how) => globalThis.blockWindows ? null : open(url, 'approval', how) }` })
if (engine !== 'chromium') await context.addInitScript({ content: `{ const made = () => ({ rawId: new ArrayBuffer(4), id: 'AAAAAA', type: 'public-key', response: { clientDataJSON: new ArrayBuffer(1), authenticatorData: new ArrayBuffer(1), signature: new ArrayBuffer(1), userHandle: null, attestationObject: new ArrayBuffer(1), getTransports: () => [] },
  getClientExtensionResults: () => ({ prf: { enabled: true, results: { first: new Uint8Array(32).fill(5).buffer } } }) })
  Object.defineProperty(globalThis, 'PublicKeyCredential', { configurable: true, value: function PublicKeyCredential() {} })
  Object.defineProperty(navigator, 'credentials', { configurable: true, value: { create: async () => made(), get: async () => made() } }) }` })
await context.route(`${PAGE}**`, async route => {
  const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = files[name]
  await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
})
await context.route(`${WINDOW}**`, route => route.fulfill(new URL(route.request().url()).pathname === '/code.js' ? { body: window, contentType: 'text/javascript' }
  : { body: '<!doctype html><meta charset="utf-8"><title>Approve</title><link rel="icon" href="data:,"><main></main><script type="module" src="/code.js"></script>', contentType: 'text/html', headers: { 'Content-Security-Policy': "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; img-src data:; frame-ancestors 'none'" } }))
const page = await context.newPage()
let popup: Page | null = null
context.on('page', p => { popup = p; p.on('pageerror', e => errors.push(`window: ${e.message}`)) })
page.on('pageerror', e => errors.push(e.message)); page.on('console', m => { if (m.type() === 'error') errors.push(m.text()) })
context.setDefaultTimeout(20_000)
try {
  const step = async (what: string, run: () => Promise<unknown>) => { const t = Date.now(); await run(); console.log(`${engine} passkey: ${what}, ${Date.now() - t} ms`) }
  const a = page.locator('#a'), sheet = page.locator('dialog[data-approval][open]'), press = (name: string) => a.getByRole('button', { name, exact: true }).click(), PAY = 'Pay 12.50 points to Bea (directory)'
  /** The window that `run` opens, or asks again. */
  const asks = async (run: () => Promise<unknown>): Promise<Page> => {
    if (popup) { await Promise.all([popup.waitForEvent('load'), run()]); return popup }
    const [opened] = await Promise.all([context.waitForEvent('page'), run()])
    if (engine === 'chromium') {
      const cdp = await context.newCDPSession(opened)
      await cdp.send('WebAuthn.enable')
      await cdp.send('WebAuthn.addVirtualAuthenticator', { options: { protocol: 'ctap2', transport: 'internal', hasResidentKey: true, hasUserVerification: true, hasPrf: true, isUserVerified: true, automaticPresenceSimulation: true } })
    }
    return opened
  }
  const enter = async () => { await press('Pay someone'); await a.getByText('Bea').click(); await a.getByLabel('Amount').fill('12.5'); await a.getByRole('button', { name: PAY, exact: true }).waitFor(); await page.waitForTimeout(260) }
  await step('it asks for the passkey first', async () => {
    await page.goto(PAGE); await sheet.getByText('Use your passkey for money here').waitFor(); await picture(page, 'first')
    const w = await asks(() => sheet.getByRole('button', { name: 'Use my passkey' }).click())
    await w.getByRole('button').first().waitFor(); await picture(w, 'window-key'); await w.waitForTimeout(900)
    const make = w.getByRole('button', { name: /make|create|new/iu })
    await (await make.count() > 0 ? make.first() : w.getByRole('button', { name: 'Use my passkey' })).click()
    await sheet.waitFor({ state: 'detached' }); await a.getByText('50.00 points').first().waitFor()
  })
  await step('they decline, and nothing goes out', async () => {
    await enter(); const w = await asks(() => press(PAY))
    await w.getByText('Pay 12.5 “points” [1]?').waitFor(); await picture(w, 'window-pay'); await w.waitForTimeout(900)
    await w.getByRole('button').filter({ hasNotText: 'Pay' }).first().click()
    await a.getByText('Not done').first().waitFor(); await press('OK'); await a.getByText('50.00 points').first().waitFor()
  })
  await step('they agree, and it is paid once', async () => {
    await enter(); const w = await asks(() => a.getByRole('button', { name: PAY, exact: true }).dblclick())
    await w.waitForTimeout(900); await w.getByRole('button', { name: /^Pay/u }).click()
    await a.getByText('Done', { exact: true }).waitFor(); await picture(page, 'done'); await press('OK')
    await a.getByText('37.50 points').first().waitFor(); await page.locator('#b').getByText('12.50 points').first().waitFor()
  })
  await step('where no window may open, a button asks for it', async () => {
    await enter(); await page.evaluate('globalThis.blockWindows = true'); await press(PAY); await sheet.getByText('Confirm with your passkey').waitFor(); await picture(page, 'blocked')
    await page.evaluate('globalThis.blockWindows = false')
    const w = await asks(() => sheet.getByRole('button', { name: 'Open it' }).click())
    await w.waitForTimeout(900); await w.getByRole('button', { name: /^Pay/u }).click()
    await a.getByText('Done', { exact: true }).waitFor(); await press('OK'); await a.getByText('25.00 points').first().waitFor()
  })
  assert.deepEqual(errors, [])
  console.log(`${engine} passkey: passed`)
} catch (error) {
  process.exitCode = 1; console.log(`${engine} passkey: FAILED`, (error as Error).message.slice(0, 700), errors.slice(0, 5), popup ? await (popup as Page).locator('body').innerText().catch(() => '') : 'no window')
  await picture(page, 'failed')
} finally { await browser.close() }
