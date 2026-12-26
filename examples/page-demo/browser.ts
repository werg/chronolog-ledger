/**
 * The demo on a real page: a local Tendriller host, an encrypted page, two browsers with a key each
 * (the second one a phone's size). Needs Node 24, Playwright's Chromium and a built Tendriller checkout:
 *
 *   node examples/page-demo/browser.ts <tendriller checkout> [directory for screenshots]
 *
 * It leans on Tendriller's own test fixture, so it is no part of `check:all`.
 */
import assert from 'node:assert/strict'
import { execFile, type ExecFileOptions } from 'node:child_process'
import { existsSync } from 'node:fs'
import { cp, mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { promisify } from 'node:util'

interface PackageJson {
  readonly version: string
}

interface NpmPackEntry {
  readonly filename: string
}

interface PageCreateResult {
  readonly id: string
}

interface PagePublishResult {
  readonly encrypted: boolean
}

interface PageRecord {
  readonly page_url: string
}

interface AgentEvent {
  readonly page?: string
  readonly canAuthor?: boolean
}

interface PackedHost {
  readonly service: string
  dispose(): Promise<void>
}

interface AgentProgram {
  waitFor(predicate: (event: AgentEvent) => boolean, label: string, timeoutMs: number): Promise<void>
  stop(): Promise<void>
}

interface PlaywrightLocator {
  first(): PlaywrightLocator
  locator(selector: string, options?: { readonly hasText?: string }): PlaywrightLocator
  getByRole(role: string, options?: { readonly name?: string; readonly exact?: boolean }): PlaywrightLocator
  fill(value: string, options?: { readonly timeout?: number }): Promise<void>
  click(options?: { readonly timeout?: number }): Promise<void>
  check(options?: { readonly force?: boolean; readonly timeout?: number }): Promise<void>
  waitFor(options?: { readonly timeout?: number }): Promise<void>
  inputValue(): Promise<string>
  innerText(): Promise<string>
}

interface PlaywrightConsoleMessage {
  type(): string
  text(): string
}

interface PlaywrightPage {
  readonly keyboard: { press(key: string): Promise<void> }
  on(event: 'pageerror', listener: (error: Error) => void): void
  on(event: 'console', listener: (message: PlaywrightConsoleMessage) => void): void
  goto(url: string): Promise<unknown>
  waitForURL(url: RegExp, options?: { readonly timeout?: number }): Promise<void>
  reload(): Promise<unknown>
  waitForTimeout(ms: number): Promise<void>
  screenshot(options: { readonly path: string; readonly fullPage?: boolean }): Promise<Buffer>
  locator(selector: string, options?: { readonly hasText?: string }): PlaywrightLocator
  getByLabel(text: string, options?: { readonly exact?: boolean }): PlaywrightLocator
  getByRole(role: string, options?: { readonly name?: string; readonly exact?: boolean }): PlaywrightLocator
  getByText(text: string): PlaywrightLocator
}

interface PlaywrightCookie {
  readonly name: string
  readonly value: string
  readonly domain: string
  readonly path: string
  readonly secure: boolean
  readonly httpOnly: boolean
  readonly sameSite: 'Lax' | 'Strict' | 'None'
}

interface PlaywrightContext {
  addCookies(cookies: readonly PlaywrightCookie[]): Promise<void>
  newPage(): Promise<PlaywrightPage>
}

interface PlaywrightBrowser {
  newContext(options: { readonly viewport: { readonly width: number; readonly height: number } }): Promise<PlaywrightContext>
  close(): Promise<void>
}

interface PlaywrightModule {
  readonly chromium: { launch(options: Record<string, unknown>): Promise<PlaywrightBrowser> }
}

interface UndiciModule {
  readonly setGlobalDispatcher: (dispatcher: unknown) => void
}

interface FirstAppFixture {
  readonly FIXTURE_OWNER: { readonly email: string; readonly token: string }
  chooseSeparateAccess(page: PlaywrightPage): Promise<void>
  createLocalDispatcher(): unknown
  fixtureBrowserOptions(options: { readonly certificatePin: string; readonly port: number }): Record<string, unknown>
  localCertificatePin(port: number): Promise<string>
  startAgentProgram(options: { readonly cwd: string; readonly preload: string; readonly cli: string; readonly events: AgentEvent[] }): AgentProgram
  startPackedHost(options: { readonly root: string; readonly engine: string; readonly directory: string; readonly port: number }): Promise<PackedHost>
  writeLocalNetworkPreload(path: string): Promise<string>
}

interface World {
  readonly host: PackedHost
  readonly app: string
  readonly preload: string
  readonly cli: string
  readonly node: <T>(args: readonly string[]) => Promise<T>
}

const root = resolve(process.argv[2] ?? '../tendriller')
const port = 8941
const execute = promisify(execFile)
const require = createRequire(join(root, 'package.json'))
const { chromium } = require('@playwright/test') as PlaywrightModule
const { setGlobalDispatcher } = require('undici') as UndiciModule

const fixtureCandidates = [
  join(root, 'scripts/first-app-fixture.ts'),
  join(root, 'scripts/first-app-fixture.mjs'),
]
const fixturePath = fixtureCandidates.find(candidate => existsSync(candidate)) ?? fixtureCandidates[1]!
const {
  chooseSeparateAccess, createLocalDispatcher, FIXTURE_OWNER, fixtureBrowserOptions, localCertificatePin, startAgentProgram, startPackedHost, writeLocalNetworkPreload,
} = (await import(pathToFileURL(fixturePath).href)) as FirstAppFixture

setGlobalDispatcher(createLocalDispatcher())
const jsonFile = async <T>(path: string): Promise<T> => JSON.parse(await readFile(path, 'utf8')) as T
const here = fileURLToPath(new URL('.', import.meta.url))

async function setupWorld(directory: string): Promise<World> {
  const version = (await jsonFile<PackageJson>(join(root, 'package.json'))).version
  const archive = (name: string): string => join(root, 'dist', `tendriller-${name}-${version}.tgz`)
  const app = join(directory, 'application')
  const engine = join(directory, 'engine')
  await mkdir(app, { recursive: true })
  await mkdir(engine, { recursive: true })
  const run = async (command: string, args: readonly string[], opts: ExecFileOptions = {}): Promise<string> =>
    String((await execute(command, args, { cwd: app, timeout: 300_000, maxBuffer: 64 * 1024 * 1024, ...opts })).stdout)
  await run('tar', ['-xzf', archive('engine'), '-C', engine])
  const host = await startPackedHost({ root, engine, directory, port })
  try {
    const choice = await fetch(host.service + '/dashboard/access', {
      method: 'POST', redirect: 'manual',
      headers: { Cookie: `__Host-tendriller=${FIXTURE_OWNER.token}`, Origin: host.service, 'Content-Type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams({ choice: 'separate', next: '/dashboard/pages' }),
    })
    assert.ok([302, 303].includes(choice.status))
    await choice.body?.cancel()
    const source = await fetch(`${host.service}/downloads/tendriller-first-app.tgz`)
    assert.equal(source.status, 200)
    await writeFile(join(directory, 'first-app.tgz'), new Uint8Array(await source.arrayBuffer()))
    await run('tar', ['-xzf', join(directory, 'first-app.tgz'), '-C', app])
    const pack = async (name: string): Promise<string> => {
      const result = JSON.parse(await run('npm', ['pack', '--ignore-scripts', '--offline', '--json', '--pack-destination', directory, name.startsWith('@chronolog/') ? join(root, 'node_modules', name) : dirname(require.resolve(`${name}/package.json`))])) as readonly NpmPackEntry[]
      const entry = result[0]
      assert.ok(entry, `npm pack returned no archive for ${name}`)
      return join(directory, entry.filename)
    }
    const chronolog = { pack: await pack('@chronolog/pack'), session: await pack('@chronolog/peer-session') }
    await run('npm', ['install', '--ignore-scripts', '--no-audit', '--no-fund', '--prefer-offline',
      archive('sdk'), archive('kit'), archive('tools'), chronolog.pack, chronolog.session,
      await pack('esbuild'), await pack(`@esbuild/${process.platform}-${process.arch}`)])
    const preload = await writeLocalNetworkPreload(join(directory, 'local-network.mjs'))
    const cli = join(app, 'node_modules/@tendriller/tools/bin/tendril.mjs')
    const node = async <T>(args: readonly string[]): Promise<T> => JSON.parse(await run(process.execPath, ['--import', preload, ...args])) as T
    await node<unknown>([cli, 'workspace', 'init', '--service', host.service, '--owner', FIXTURE_OWNER.email, '--handle', 'ledger'])
    return { host, app, preload, cli, node }
  } catch (error) { await host.dispose().catch(() => {}); throw error }
}

const directory = await mkdtemp(join(tmpdir(), 'ledger-page-'))
const built = join(directory, 'page')
const shots = resolve(process.argv[3] ?? join(directory, 'shots'))
let w: World | undefined
let browser: PlaywrightBrowser | undefined
let agent: AgentProgram | undefined
let failed = false
try {
  await mkdir(shots, { recursive: true })
  await execute(process.execPath, ['--import', 'tsx', join(here, 'build.ts'), built], { cwd: join(here, '../..') })
  w = await setupWorld(directory)
  browser = await chromium.launch(fixtureBrowserOptions({ certificatePin: await localCertificatePin(port), port }))
  const page = await w.node<PageCreateResult>([w.cli, 'page', 'new', 'money', '--name', 'Group money', '--handle', 'group-money'])
  await cp(built, join(w.app, 'pages', 'money'), { recursive: true })
  await w.node<unknown>([w.cli, 'page', 'init', 'money'])
  const events: AgentEvent[] = []
  agent = startAgentProgram({ cwd: w.app, preload: w.preload, cli: w.cli, events })
  await agent.waitFor(v => v.page === page.id && v.canAuthor === true, 'agent ready', 180_000)
  const published = await w.node<PagePublishResult>([w.cli, 'page', 'publish', 'money'])
  console.log('published, encrypted:', published.encrypted)
  const record = await jsonFile<PageRecord>(join(w.app, '.tendriller/pages', page.id, 'page.json'))
  const errors: string[] = []
  const launchedBrowser = browser
  const visit = async (name: string): Promise<PlaywrightPage> => {
    const context = await launchedBrowser.newContext({ viewport: name === 'guest' ? { width: 390, height: 844 } : { width: 900, height: 900 } })
    await context.addCookies([{ name: '__Host-tendriller', value: FIXTURE_OWNER.token, domain: 'service.localhost', path: '/', secure: true, httpOnly: true, sameSite: 'Lax' }])
    const tab = await context.newPage()
    tab.on('pageerror', e => errors.push(name + ': ' + e.message))
    tab.on('console', m => { if (['error', 'warning'].includes(m.type())) console.log(name, m.type(), m.text().slice(0, 300)) })
    await tab.goto(record.page_url)
    return tab
  }
  const step = async (tab: PlaywrightPage, what: string, runStep: () => Promise<void>): Promise<void> => {
    const t = Date.now()
    try { await runStep(); console.log('ok', what, Date.now() - t, 'ms') }
    catch (e) { await tab.screenshot({ path: shots + '/failed.png', fullPage: true }); console.log('BODY', (await tab.locator('body').innerText()).slice(0, 1500)); throw e }
  }
  const introduce = async (tab: PlaywrightPage, name: string): Promise<void> => {
    await tab.getByLabel('Name', { exact: false }).first().fill(name, { timeout: 45_000 })
    await tab.getByRole('button', { name: 'Save' }).click()
  }
  const owner = await visit('owner')
  await step(owner, 'owner signs in', async () => { await chooseSeparateAccess(owner); await owner.waitForURL(/pages\.localhost/, { timeout: 45_000 }) })
  await step(owner, 'owner names', () => introduce(owner, 'Ada'))
  await step(owner, 'owner sets up', async () => {
    await owner.getByLabel('What it is called').fill('points', { timeout: 60_000 })
    await owner.getByLabel('First amount').fill('1000')
    await owner.getByRole('button', { name: 'Continue' }).click()
    await owner.getByRole('dialog', { name: 'Check before you sign' }).waitFor({ timeout: 60_000 })
    await owner.screenshot({ path: shots + '/review-issue.png' })
    await owner.getByRole('button', { name: 'Sign' }).click()
    await owner.locator('[data-balance=me]', { hasText: '1000 points' }).waitFor({ timeout: 60_000 })
  })
  await owner.screenshot({ path: shots + '/home.png' })
  await step(owner, 'reload keeps it', async () => { await owner.reload(); await owner.locator('[data-balance=me]', { hasText: '1000 points' }).waitFor({ timeout: 60_000 }) })
  await step(owner, 'owner invites', async () => {
    await owner.getByRole('button', { name: 'More', exact: true }).click()
    await owner.getByText('Devices & access').first().click()
    const sheet = owner.locator('.ds-sheet[open]')
    await owner.waitForTimeout(1500)
    await sheet.locator('label', { hasText: 'One-time link' }).locator('input').check({ force: true, timeout: 30_000 })
    await sheet.getByRole('button', { name: 'Create invite' }).click()
    const input = sheet.locator('.invite-created input'); await input.waitFor({ timeout: 30_000 })
    assert.match(await input.inputValue(), /#invite=/)
    await owner.keyboard.press('Escape')
  })
  const guest = await visit('guest')
  await step(guest, 'guest names', () => introduce(guest, 'Bo'))
  await step(guest, 'guest sees money', () => guest.locator('[data-balance=me]', { hasText: '0 points' }).waitFor({ timeout: 45_000 }))
  await step(owner, 'owner pays guest', async () => {
    await owner.locator('li', { hasText: 'Bo' }).waitFor({ timeout: 60_000 })
    await owner.getByRole('button', { name: 'Pay someone' }).click()
    await owner.locator('.ds-sheet[open] input[type=radio]').first().check({ force: true })
    await owner.getByLabel('Amount').fill('12.50')
    await owner.getByRole('button', { name: 'Continue' }).click()
    await owner.screenshot({ path: shots + '/review-pay.png' })
    await owner.getByRole('button', { name: 'Sign' }).click()
    await owner.locator('[data-balance=me]', { hasText: '987.5 points' }).waitFor({ timeout: 60_000 })
  })
  await step(guest, 'guest receives', () => guest.locator('[data-balance=me]', { hasText: '12.5 points' }).waitFor({ timeout: 60_000 }))
  await guest.screenshot({ path: shots + '/guest.png' })
  const day = (n: number): string => new Date(Date.now() + n * 86_400_000).toISOString().slice(0, 10)
  const setAside = (amount: string): Promise<void> => step(owner, 'owner sets aside ' + amount, async () => {
    await owner.getByRole('button', { name: 'Pay someone' }).click()
    await owner.locator('.ds-sheet[open] input[type=radio]').first().check({ force: true })
    await owner.getByLabel('Amount').fill(amount)
    await owner.getByLabel('Only set aside until').fill(day(2))
    await owner.getByRole('button', { name: 'Continue' }).click()
    await owner.getByRole('dialog', { name: 'Check before you sign' }).waitFor()
    await owner.getByRole('button', { name: 'Sign' }).click()
  })
  await setAside('100')
  await step(owner, 'it left the account', () => owner.locator('[data-balance=me]', { hasText: '887.5 points' }).waitFor({ timeout: 30_000 }))
  await step(guest, 'guest keeps it', async () => {
    await guest.getByRole('button', { name: 'Keep it' }).waitFor({ timeout: 30_000 })
    await guest.screenshot({ path: shots + '/guest-hold.png' })
    await guest.getByRole('button', { name: 'Keep it' }).click()
    await guest.screenshot({ path: shots + '/guest-review.png' })
    await guest.getByRole('button', { name: 'Sign' }).click()
    await guest.locator('[data-balance=me]', { hasText: '112.5 points' }).waitFor({ timeout: 30_000 })
  })
  await setAside('50')
  await step(guest, 'and gives back what they do not want', async () => {
    await guest.getByRole('button', { name: 'Give it back' }).click({ timeout: 30_000 })
    await guest.getByRole('button', { name: 'Sign' }).click()
    await owner.locator('[data-balance=me]', { hasText: '887.5 points' }).waitFor({ timeout: 30_000 })
  })
  await step(owner, 'too much is refused in words', async () => {
    await owner.getByRole('button', { name: 'Pay someone' }).click()
    await owner.locator('.ds-sheet[open] input[type=radio]').first().check({ force: true })
    await owner.getByLabel('Amount').fill('5000')
    await owner.getByRole('button', { name: 'Continue' }).click()
    await owner.getByRole('button', { name: 'Sign' }).click()
    await owner.getByText('The account does not hold that much.').waitFor({ timeout: 30_000 })
  })
  assert.deepEqual(errors, [])
} catch (error) { failed = true; console.error(error) } finally {
  await agent?.stop().catch(() => {})
  await browser?.close().catch(() => {})
  await w?.host.dispose().catch(() => {})
  await rm(directory, { recursive: true, force: true }).catch(() => {})
}
console.log(failed ? 'FAILED' : 'passed')
process.exit(failed ? 1 : 0)
