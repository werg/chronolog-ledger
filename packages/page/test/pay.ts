/** An app that signs in a browser, on a ledger with two devices, taken from a log that checked its proof: `node_modules/.bin/tsx packages/page/test/pay.ts chromium [folder for pictures] [Pay|Account|Wallet|Pool|AgentControl|Shared|CrossLedger]`, after `pnpm ui all`. */
import assert from 'node:assert/strict'
import { mkdir } from 'node:fs/promises'
import { join } from 'node:path'
import { chromium, firefox, webkit } from 'playwright-core'
import { made, overLedger, tried } from '../scripts/apps.js'

const [engine = 'chromium', shots, app = 'Pay'] = process.argv.slice(2)
const files = await tried({ program: new TextDecoder().decode(await made(`${app}.program`)), module: app, title: 'Money', release: { spec: await made(`${app}.spec.json`), release: await made(`${app}.release`) }, over: await overLedger(app) })
const browser = await { chromium, firefox, webkit }[engine as 'chromium'].launch(), page = await browser.newPage({ viewport: { width: 1600, height: 700 } }), errors: string[] = []
if (shots) await mkdir(shots, { recursive: true })
try {
  page.on('pageerror', e => errors.push(e.message)); page.on('console', m => { if (m.type() === 'error') errors.push(m.text()) })
  await page.route('http://localhost:8124/**', async route => {
    const name = new URL(route.request().url()).pathname.slice(1) || 'index.html', body = files[name]
    await route.fulfill(body === undefined ? { status: 404 } : { body, contentType: name.endsWith('.html') ? 'text/html' : 'text/javascript' })
  })
  page.setDefaultTimeout(20_000)
  // The app's proof is checked for both people first
  const opens = { timeout: 90_000 }
  const step = async (what: string, run: () => Promise<unknown>) => { const t = Date.now(); await run(); console.log(`${engine} ${app}: ${what}, ${Date.now() - t} ms`) }
  // The Guard takes no press of what has only just appeared
  const a = page.locator('#a'), b = page.locator('#b'), press = async (who: typeof a, name: string) => { const button = who.getByRole('button', { name, exact: true }); await button.waitFor(); await page.waitForTimeout(260); await button.click() }, shot = (name: string) => (shots ? page.screenshot({ path: join(shots, `${engine}-${app.toLowerCase()}-${name}.png`) }) : null)
  /** Everything but an everyday payment stands on the Guard's sheet first. */
  const agree = async (says: readonly string[], confirm: string) => {
    const sheet = page.locator('dialog.ui-guard-sheet[open]')
    await sheet.waitFor(); for (const text of says) await sheet.getByText(text, { exact: true }).waitFor()
    await page.waitForTimeout(260); await shot('sheet'); await sheet.getByRole('button', { name: confirm, exact: true }).click(); await sheet.waitFor({ state: 'detached' })
  }
  const pick = async (label: string, option: string) => { await a.getByRole('combobox', { name: label }).click(); await page.waitForTimeout(300); await page.getByRole('option', { name: option }).click(); await page.waitForTimeout(300) }
  if (app === 'Pay') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('50.00 points').waitFor(opens); await b.getByText('Your balance').waitFor() })
    await shot('home')
    await step('Ada enters more than she has', async () => {
      await press(a, 'Pay someone'); await a.getByText('Bea').waitFor(); await page.waitForTimeout(260); await a.getByText('Bea').click(); await a.getByLabel('Amount').pressSequentially('50.01')
      assert(await a.getByRole('button', { name: 'Pay 50.01 points to Bea (directory)' }).isDisabled())
      await a.getByText('You have 50.00 points', { exact: true }).nth(1).waitFor()
    })
    await step('Ada pays', async () => {
      await a.getByLabel('Amount').fill('12.5')
      const payBtn = a.getByRole('button', { name: 'Pay 12.50 points to Bea (directory)', exact: true })
      await payBtn.waitFor(); await page.waitForTimeout(260); await shot('amount')
      await payBtn.dblclick()
      await a.getByText('Done', { exact: true }).waitFor(); await shot('done')
    })
    await step('both have it, once', async () => { await press(a, 'OK'); await a.getByText('37.50 points').first().waitFor(); await b.getByText('12.50 points').first().waitFor() })
  } else if (app === 'Wallet') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByRole('heading', { name: 'Shop', exact: true }).waitFor(opens); await a.getByText('50.00 points').first().waitFor(); await a.getByText('9.00 stamps').first().waitFor() })
    await shot('home')
    await step('Ada pays on one ledger, and the button says on which', async () => {
      const to = a.getByRole('combobox', { name: 'To' }).nth(1)
      await to.click(); await page.waitForTimeout(300); await page.getByRole('option', { name: 'Bea' }).click(); await page.waitForTimeout(300)
      await a.getByLabel('Amount in stamps').fill('2.5'); await page.waitForTimeout(260); await shot('amount')
      await press(a, 'Shop: Pay 2.50 stamps to Bea (directory)')
      await a.getByText('6.50 stamps').first().waitFor(); await a.getByText('Done', { exact: true }).waitFor()
    })
    await step('the other has lost nothing, and Bea has it', async () => { await a.getByText('50.00 points').first().waitFor(); await b.getByText('27.50 stamps').first().waitFor() })
    await shot('done')
  } else if (app === 'CrossLedger') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('50.00 points', { exact: true }).waitFor(opens); await b.getByText('Receive leg · Club').waitFor() })
    await step('Ada is told why she can\'t set aside what she doesn\'t have', async () => {
      await a.getByLabel('Amount to lock (points)').fill('50,01'); await a.getByLabel('Expected in return (stamps)').fill('5'); await a.getByText('You have 50.00 points', { exact: true }).waitFor()
      assert(await a.getByRole('button', { name: 'Lock cross-ledger deal' }).isDisabled())
    })
    await step('Ada sets some aside on one ledger', async () => {
      await a.getByLabel('Amount to lock (points)').fill('10,5'); await shot('amount')
      await press(a, 'Lock cross-ledger deal'); await agree(['10.50 points', '5.00 stamps', '1 days'], 'Lock funds')
      await a.getByText('39.50 points', { exact: true }).waitFor(); await a.getByText(/^You can have it back after /u).waitFor(); await shot('locked')
    })
    await step('Bea takes it there', async () => {
      await press(b, 'Claim counterparty lock'); await agree(['10.50 points'], 'Claim funds')
      await b.getByText('10.50 points', { exact: true }).waitFor()
    })
    await shot('done')
  } else if (app === 'Pool') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('10.00 points / 10.00 gold').waitFor(opens); await b.getByText('10.00 points / 10.00 gold').waitFor() })
    await shot('home')
    await step('Ada swaps 2.00 points for at least 1.50 gold via Guard sheet', async () => {
      await a.getByLabel('Bring (points)').fill('2')
      await a.getByLabel('Minimum (gold)').fill('1.5')
      await page.waitForTimeout(260)
      await press(a, 'Swap')
      await agree(['Swap in pool', 'points -> gold', '2.00 points', '1.50 gold'], 'Swap')
      await a.getByText('Done on ledger').waitFor()
      await b.getByText('12.00 points /').waitFor()
    })
    await shot('swapped')
    await step('Ada leaves pool unconditionally via Guard sheet', async () => {
      await page.waitForTimeout(260)
      await press(a, 'Leave pool')
      await agree(['Burn shares'], 'Leave pool')
      await a.getByText('0.00 points / 0.00 gold').waitFor()
      await b.getByText('0.00 points / 0.00 gold').waitFor()
    })
  } else if (app === 'AgentControl') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('10.00 points', { exact: true }).first().waitFor(opens); await b.getByText('Only its owner can stop it').waitFor() })
    await shot('home')
    await step('Ada lets it spend more', async () => {
      await a.getByLabel('Each payment at most, now 5.00 points').fill('6'); await a.getByLabel('In each period at most, now 10.00 points').fill('7.5'); await page.waitForTimeout(260)
      await press(a, 'Set limits'); await agree(['Travel agent', '6.00 points', '7.50 points', '1 day'], 'Set limits')
      await b.getByText('Spent in this period: 0.00 points of 7.50 points').waitFor()
    })
    await step('Ada stops it and has all of it back', async () => {
      await page.waitForTimeout(260); await press(a, 'Stop agent'); await agree(['Comes back to you', '10.00 points'], 'Stop and take back')
      await a.getByText('You have 50.00 points').waitFor(); await b.getByText('Stopped', { exact: true }).waitFor()
    })
    await shot('stopped')
  } else if (app === 'Shared') {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('10.00 points', { exact: true }).waitFor(opens); await b.getByText('10.00 points', { exact: true }).waitFor() })
    await step('Ada proposes a payment', async () => {
      await pick('To', 'Bea (directory)'); await a.getByLabel('Amount', { exact: true }).fill('2.5'); await page.waitForTimeout(260); await press(a, 'Propose')
      await agree(['Propose a payment', 'Bea (directory)', '2.50 points', 'It waits until it has 1 more vote'], 'Propose it')
      await b.getByText('2.50 points to Bea (directory)').waitFor()
    })
    await shot('waits')
    await step('Bea agrees, and it is paid', async () => {
      await page.waitForTimeout(260); await press(b, 'Agree'); await agree(['Agree to a payment', '2.50 points', 'Ada', 'It is paid now'], 'Agree')
      await a.getByText('7.50 points', { exact: true }).waitFor(); await b.getByText('You have 2.50 points').waitFor()
    })
    await shot('paid')
  } else {
    await step('open', async () => { await page.goto('http://localhost:8124/'); await a.getByText('50.00 points').waitFor(opens) })
    await step('Ada pays', async () => {
      await pick('To', 'Bea (directory)'); await a.getByLabel('Amount in points').pressSequentially('12.5')
      const button = a.getByRole('button', { name: 'Pay 12.50 points to Bea (directory)', exact: true })
      await button.waitFor(); await page.waitForTimeout(260); await shot('amount'); await button.dblclick()
      await a.getByText('37.50 points').waitFor(); await b.getByText('12.50 points').waitFor()
    })
    await step('Ada pays more than every day', async () => {
      await a.getByLabel('Amount in points').fill('20.01'); await page.waitForTimeout(260); await press(a, 'Pay')
      await agree(['Pay 20.01 points to Bea (directory)'], 'Pay'); await a.getByText('17.49 points').waitFor()
    })
    await step('Ada offers some', async () => {
      await a.getByRole('tab', { name: 'Set aside' }).click(); await a.getByLabel('Amount in points').fill('5'); await a.getByLabel('Price in gold').fill('1'); await page.waitForTimeout(260); await press(a, 'Set aside')
      await agree(['Offer money', 'Set aside', '5.00 points', 'For at least', '1.00 gold', 'Days', '7'], 'Offer it'); await a.getByText('12.49 points').waitFor()
    })
    await step('Bea may take some', async () => {
      await press(a, 'For somebody to take'); await pick('Who', 'Bea (directory)'); await a.getByLabel('Amount in points').fill('3'); await page.waitForTimeout(260); await press(a, 'Allow')
      // Nothing moves until it is taken
      await agree(['Let somebody take money', 'Bea (directory)', '3.00 points'], 'Allow it'); await a.getByRole('button', { name: 'Take back 3.00 points, for Bea (directory), until ' }).waitFor(); await a.getByText('12.49 points').waitFor()
    })
    await shot('aside')
    await step('Ada takes both back', async () => {
      for (const what of ['5.00 points, offered for 1.00 gold', '3.00 points, for Bea (directory)']) {
        const button = a.getByRole('button', { name: `Take back ${what}, until ` })
        await page.waitForTimeout(260); await button.click(); await button.waitFor({ state: 'detached' })
      }
      await a.getByText('17.49 points').waitFor()
      assert.equal(await a.getByRole('button', { name: 'Take back' }).count(), 0)
    })
  }
  assert.deepEqual(errors, [])
  console.log(`${engine} ${app}: passed`)
} catch (error) { process.exitCode = 1; console.log(`${engine} ${app}: FAILED`, (error as Error).message.slice(0, 900), errors.slice(0, 5)); if (shots) await page.screenshot({ path: join(shots, `${engine}-${app.toLowerCase()}-failed.png`) }).catch(() => {}) } finally { await browser.close() }
