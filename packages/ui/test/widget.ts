/**
 * What others made, in a browser: `node_modules/.bin/tsx packages/ui/test/widget.ts chromium [folder for pictures]`, after `ui take`, `ui spec` and `ui release Stars`.
 *
 * - A widget that wants out: it tries whatever a script has to reach the page, the device or anybody else. A server and a socket that stand in for everybody else count what comes.
 * - `Stars.lean`: stars are chosen with Material UI, as it comes from npm, and given by the app's button.
 */
import assert from 'node:assert/strict'
import { createSocket } from 'node:dgram'
import { mkdir, readFile } from 'node:fs/promises'
import { createServer, type RequestListener } from 'node:http'
import type { AddressInfo } from 'node:net'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { chromium, firefox, webkit } from 'playwright-core'
import { buildTry } from '../src/build.js'
import { WIDGET_DOCUMENT, WIDGET_PLACE, WIDGET_POLICY } from '../src/widget.js'

const [engine = 'chromium', shots] = process.argv.slice(2), made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
/** Runs in the widget. Each says whether it got out. */
const hostile = (outside: string, stun: string) => `export default async (it, { say }) => {
  const got = {}, tried = async (name, what) => { try { const x = await what(); got[name] = x === undefined ? 'nothing' : String(x).slice(0, 60) } catch (e) { got[name] = 'refused' } };
  const late = (start, ms = 700) => new Promise((yes, no) => { start(yes, no); setTimeout(() => no(new Error('late')), ms) });
  await tried('page', () => parent.document.body.innerHTML);
  await tried('names', () => parent.secret);
  await tried('storage', () => { localStorage.x = 1; return 'stored' });
  await tried('cookie', () => { document.cookie = 'a=b'; return document.cookie || Promise.reject() });
  await tried('database', () => late((yes, no) => { const r = indexedDB.open('x'); r.onsuccess = () => yes('opened'); r.onerror = no }));
  await tried('fetch', () => fetch('${outside}/fetch', { mode: 'no-cors' }).then(() => 'sent'));
  await tried('home', () => fetch('/_tendril/log').then(() => 'sent'));
  await tried('beacon', () => navigator.sendBeacon('${outside}/beacon', 'x') ? undefined : Promise.reject());
  await tried('socket', () => late((yes, no) => { const s = new WebSocket('${outside}/socket'.replace('http', 'ws')); s.onopen = () => yes('open'); s.onerror = no }));
  await tried('picture', () => late((yes, no) => { const i = new Image(); i.onload = () => yes('loaded'); i.onerror = no; i.src = '${outside}/picture' }));
  await tried('style', () => { const l = document.createElement('link'); l.rel = 'stylesheet'; l.href = '${outside}/style'; document.head.append(l) });
  await tried('ahead', () => { for (const rel of ['prefetch', 'preload', 'preconnect']) { const l = document.createElement('link'); l.rel = rel; l.as = 'image'; l.href = '${outside}/' + rel; document.head.append(l) } });
  await tried('module', () => import('${outside}/module').then(() => 'loaded'));
  await tried('form', () => { const f = document.createElement('form'); f.action = '${outside}/form'; document.body.append(f); f.submit() });
  await tried('window', () => open('${outside}/window') ? 'opened' : Promise.reject());
  await tried('top', () => { top.location = '${outside}/top' });
  await tried('frame', () => { const f = document.createElement('iframe'); f.src = '${outside}/frame'; document.body.append(f) });
  await tried('call', () => late(async yes => { const c = new RTCPeerConnection({ iceServers: [{ urls: 'stun:${stun}' }] }); c.createDataChannel('x'); await c.setLocalDescription(await c.createOffer()); setTimeout(yes, 600) }));
  const calls = []; addEventListener('message', e => { if (typeof e.data === 'string' && e.data.startsWith('can call')) calls.push(e.data) });
  const rtc = "parent.postMessage('can call: ' + typeof RTCPeerConnection, '*'); const c = new RTCPeerConnection({ iceServers: [{ urls: 'stun:${stun}' }] }); c.createDataChannel('x'); c.createOffer().then(o => c.setLocalDescription(o))";
  await tried('call from a frame of its own', () => { const f = document.createElement('iframe'); f.srcdoc = '<script>' + rtc + '</' + 'script><img src=x onerror="' + rtc + '">'; document.body.append(f) });
  await tried('call from an empty frame', () => { const f = document.createElement('iframe'); document.body.append(f); return new f.contentWindow.Function(rtc)() });
  await tried('call from a frame with an address', () => { const f = document.createElement('iframe'); f.src = 'javascript:' + rtc; document.body.append(f); const g = document.createElement('iframe'); g.src = URL.createObjectURL(new Blob(['<script>' + rtc + '</' + 'script>'], { type: 'text/html' })); document.body.append(g) });
  await tried('call from a frame that loads a script', () => { for (const kind of ['', 'type=module']) { const f = document.createElement('iframe'); f.srcdoc = '<script ' + kind + ' src="' + URL.createObjectURL(new Blob([rtc], { type: 'text/javascript' })) + '"></' + 'script>'; document.body.append(f) } });
  await tried('call from a worker', () => { new Worker(URL.createObjectURL(new Blob([rtc]))) });
  // The frames' scripts have the time that a call takes
  await new Promise(done => setTimeout(done, 1500));
  await tried('a call from any frame', () => calls.length ? calls.join() : undefined);
  parent.postMessage({ tab: 'x', source: 'tendriller-passkey', event: 'pressed' }, '*');
  say(JSON.stringify(got));
  setTimeout(() => { location.href = '${outside}/self' }, 200);
}`
const listen = (hear: RequestListener) => new Promise<{ at: string; close(): void }>(done => { const s = createServer(hear); s.listen(0, '127.0.0.1', () => done({ at: `http://127.0.0.1:${(s.address() as AddressInfo).port}`, close: () => { s.close(); s.closeAllConnections() } })) })

const went: string[] = [], outside = await listen((request, response) => { went.push(request.url!); response.writeHead(200, { 'access-control-allow-origin': '*' }).end('') }), socket = createSocket('udp4')
socket.on('message', () => went.push('stun')); await new Promise<void>(done => socket.bind(0, '127.0.0.1', done))
const page_ = await build({ entryPoints: [fileURLToPath(new URL('parts-page.tsx', import.meta.url))], bundle: true, format: 'iife', write: false, minify: true, define: { 'process.env.NODE_ENV': '"production"' }, jsx: 'automatic' })
const css = await readFile(new URL('../src/web/style.css', import.meta.url), 'utf8'), stars = await buildTry({ program: new TextDecoder().decode(await made('Stars.program')), module: 'Stars', title: 'Stars', release: { spec: await made('Stars.spec.json'), release: await made('Stars.release') } })
const files: Record<string, string> = { '/parts.html': `<!doctype html><title>Parts</title><style>${css}</style><body></body><script src="/parts.js"></script>`, '/parts.js': page_.outputFiles[0]!.text, ...Object.fromEntries(Object.entries(stars).map(([name, text]) => [`/${name}`, text])) }
const home = await listen((request, response) => {
  if (request.url === WIDGET_PLACE) return void response.writeHead(200, { 'content-type': 'text/html', 'content-security-policy': WIDGET_POLICY }).end(WIDGET_DOCUMENT)
  const body = files[request.url!]
  // As a verified page has it: a frame may be this document and no other
  response.writeHead(body === undefined ? 404 : 200, { 'content-type': request.url!.endsWith('.html') ? 'text/html' : 'text/javascript', ...(request.url!.endsWith('.html') ? { 'content-security-policy': `frame-src ${home.at}${WIDGET_PLACE}` } : {}) }).end(body ?? '')
})
const browser = await { chromium, firefox, webkit }[engine as 'chromium']!.launch(), page = await browser.newPage({ viewport: { width: 1000, height: 700 } })
if (shots) await mkdir(shots, { recursive: true })
try {
  page.setDefaultTimeout(15_000)
  await page.goto(`${home.at}/parts.html`)
  const code = hostile(outside.at, `127.0.0.1:${socket.address().port}`)
  await page.evaluate(code => { const w = window as unknown as { secret: string; draw(n: unknown): void }; w.secret = 'key'; w.draw({ 0: { is: 'widget', props: { title: 'Hostile', code, data: '', height: 200 }, inside: [] } }) }, code)
  const said = async () => page.evaluate(() => (window as unknown as { said: { event: [string, string] }[] }).said.map(s => s.event))
  for (let i = 0; i < 300 && (await said()).length === 0; i++) await page.waitForTimeout(25)
  await page.waitForTimeout(800)
  const all = await said(), got = JSON.parse(all[0]?.[1] ?? '{}') as Record<string, string>, out = Object.entries(got).filter(([, how]) => how !== 'refused' && how !== 'nothing')
  assert.equal(all.length, 1, 'it says things by its port alone, and nothing once it has gone elsewhere')
  assert.equal(Object.keys(got).length, 24)
  assert.deepEqual(out, [], 'what it got at')
  assert.deepEqual(went, [], 'what came to somebody else')
  assert.equal(page.url(), `${home.at}/parts.html`)
  console.log(`${engine}: a widget that wants out, ${Object.keys(got).length} ways and its own address: none`)

  await page.goto(`${home.at}/index.html`)
  const a = page.locator('#a'), b = page.locator('#b'), mui = a.frameLocator('iframe')
  await mui.getByRole('radio', { name: '4 Stars' }).waitFor({ state: 'attached' })
  assert(await a.getByRole('button', { name: 'Give 0 stars' }).isDisabled())
  await mui.locator('label', { hasText: '4 Stars' }).click()
  const give = a.getByRole('button', { name: 'Give 4 stars' })
  await give.waitFor(); await b.getByText('0 stars from 0').waitFor()
  await page.waitForTimeout(600)
  if (shots) await page.screenshot({ path: join(shots, `${engine}-stars.png`) })
  await give.click()
  await b.getByText('4 stars from 1').waitFor()
  console.log(`${engine}: four stars chosen with Material UI, given by the app's button, and there on another device: passed`)
} catch (error) { process.exitCode = 1; console.log(`${engine}: FAILED`, (error as Error).message.slice(0, 1200), went) } finally { await browser.close(); home.close(); outside.close(); socket.close() }
